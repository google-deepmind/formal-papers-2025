# Formalization of `arXiv:2506.23766`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the distribution of shapes of pure quartic number fields* by Sudipa
Das, Sushant Kala, Arunabha Mukhopadhyay, and Anwesh Ray.

## Source & Attribution

- **Title**: *On the distribution of shapes of pure quartic number fields*
- **Author(s)**: Sudipa Das, Sushant Kala, Arunabha Mukhopadhyay, Anwesh Ray
- **Copyright**: Copyright © 2026 Sudipa Das, Sushant Kala, Arunabha Mukhopadhyay, Anwesh Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.23766 (`arXiv:2506.23766v2`); DOI: https://doi.org/10.1017/S0013091526101515; Proc. Edinb. Math. Soc. (2) Vol 69 (2026), no. 4, pp. 1401–1430.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies encountered in the compiled source manuscript
`Apr_14.tex` (`arXiv:2506.23766v2`, DOI `10.1017/S0013091526101515`). Every discrepancy is
accompanied by a machine-checked counterexample or disproof in
`Papers/arxiv_2506_23766/Errata.lean` (proved under standard Lean axioms) and the corresponding
amended statement in the formalization.

---

### 1. Sign of the `2`-Power Exponent in the Asymptotic Denominator

- **Location**: `Apr_14.tex:443` (Theorem 1.4, `Main theorem`).
- **Source statement**: The denominator is printed as $2^{r_*/3} X^{1/3}$ where
  $r_* \in \{2, 4, 8\}$.
- **Note**: By Corollary 3.2 (`Apr_14.tex:658–665`),
  $|\Delta_m| = 2^{r_*} |a|^3 b^2 c^3$. Thus the discriminant bound $|\Delta_m| \le X$ is equivalent
  to $|a| b^{2/3} c \le (X / 2^{r_*})^{1/3} = 2^{-r_*/3} X^{1/3}$ (matching $X = 2^8 N^3$ in the
  proof at `Apr_14.tex:1410–1413`). Dividing by $2^{r_*/3} X^{1/3}$ instead of
  $2^{-r_*/3} X^{1/3}$ scales the limit by $2^{-2 r_*/3} \ne 1$.
- **Machine-checked counterexample**: `Papers.arxiv_2506_23766.erratum_denominator_two_pow` in
  `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `Papers.arxiv_2506_23766.discAbs_le_iff` and
  `main_theorem_triples_Ioc` / `main_theorem_isoClasses_Ioc` in
  `Papers/arxiv_2506_23766/MainTheorem.lean` divide by $2^{-r_*/3} X^{1/3}$.

---

### 2. Leftover $\alpha(n)$ Ratio Typo, Inclusion of $\ell = 2$, and Lemma 4.7 Proof Typo

- **Location**: `Apr_14.tex:430, 447, 449, 1107, 1254, 1265, 1374–1375, 1385`.
- **Source statement**:
  1. In Section 4 (`Apr_14.tex:1107`), $\alpha(n)$ is printed with prime factor
     $\frac{\ell - 1}{\ell + 1}$, whereas Theorem 1.4 (`Apr_14.tex:430`) and Section 4
     (`Apr_14.tex:1281, 1315, 1375`) use $\frac{\ell}{\ell + 2}$.
  2. Theorem 1.4 (`Apr_14.tex:430, 447, 449`) and Proposition 4.11
     (`Apr_14.tex:1374–1375, 1385`) run $\prod_\ell (1 - 3/\ell^2 + 2/\ell^3)$ and
     $\prod_{\ell \mid n} \frac{\ell}{\ell + 2}$ over all primes $\ell$ (including $\ell = 2$).
  3. In the proof of Lemma 4.7 (`Apr_14.tex:1254, 1265`), the count of triples with one
     coordinate divisible by $\ell$ is written as $3 \cdot \ell(\ell - 1)(\ell^2 - \ell)^2$
     instead of $3(\ell - 1)(\ell^2 - \ell)^2$ (though the stated total
     $(\ell^2 - \ell)^2(\ell^2 + 2\ell - 3)$ at `Apr_14.tex:1242` is exact).
- **Note**:
  1. For an odd prime $\ell$, the local carefree fiber count for $\ell \nmid b$ is
     $\ell(\ell - 1)^2(\ell + 2) = \ell^4(1 - 3/\ell^2 + 2/\ell^3)$ (e.g. $60$ at $\ell = 3$ over
     $\mathbb{Z}/9\mathbb{Z}$), while for $\ell \parallel b$ it is $\ell^2(\ell - 1)^2$ ($36$ at
     $\ell = 3$), giving relative ratio $\frac{\ell}{\ell + 2}$ ($3/5$ at $\ell = 3$), not
     $\frac{\ell - 1}{\ell + 1}$ ($1/2$ at $\ell = 3$).
  2. Because Proposition 4.8 (`Apr_14.tex:1278–1281`) runs over odd squarefree $n$ and the prime
     $2$ is already accounted for in the modulo-$32$ factor $n_\tau(b)/32^2$, including $\ell = 2$
     in the Euler product introduces a spurious factor $1 - 3/2^2 + 2/2^3 = 1/2$, and including
     $\ell = 2$ in $\alpha(b)$ for even $b$ introduces a spurious factor $2/(2 + 2) = 1/2$.
- **Machine-checked counterexample**: `Papers.arxiv_2506_23766.erratum_odd_carefree_per_b_count`
  in `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `card_localPrimeFiber_of_not_dvd`, `alphaTrue` (erasing `2`),
  `carefreeEulerOdd` (product over primes $\ell \ge 3$), `card_omegaFiber_div_eq`
  (`CarefreeLocal.lean`), `abs_nCarefreeTripleSet_ncard_sub_le`, `tendsto_carefreeTripleSet_div`
  (`CarefreeSieve.lean`), and `MainTheorem.lean`.

---

### 3. 2-Carefree Condition in $n_\tau(b)$ and Residue Typo in $M_{\mathrm{III}}(b)$

- **Location**: `Apr_14.tex:454–458, 1230, 1237`.
- **Source statement**:
  1. At `Apr_14.tex:1230`, $\mathcal{A}_2^\tau$ imposes $4 \nmid \bar{a}$ and
     $\bar{a}\bar{b}^2\bar{c}^3 \equiv \tau \pmod{32}$, while `Apr_14.tex:1237` defines $n_\tau(b)$
     without any $2$-carefree condition ($4 \nmid ab, bc, ca$), and `Apr_14.tex:454–458` defines
     $M_*(b)$ without $2$-carefree filtering.
  2. At `Apr_14.tex:456`, $M_{\mathrm{III}}(b)$ lists the congruence
     $\bar{a}\bar{b}^2\bar{c}^3 \equiv 4, 5, 10 \pmod{16}$ instead of $4, 5, 13 \pmod{16}$.
- **Note**:
  1. For $\tau = 4 \pmod{32}$ and $b = 1$, every solution of $a \cdot 1^2 \cdot c^3 \equiv 4 \pmod{32}$
     has $c$ odd and $4 \mid a$. Thus the unfiltered count is $16$, whereas enforcing $4 \nmid a$
     (or the full $2$-carefree condition $4 \nmid ab, bc, ca$) yields $0$. This changes the
     mod-$32$ density for Types III, IV, and V (and removes non-$2$-carefree triples from
     $\Omega_n$).
  2. Any integer $m \equiv 10 \pmod{16}$ satisfies $m \equiv 2 \pmod 4$ (Type II), whereas
     $m \equiv 5 \pmod 8$ corresponds modulo $16$ to $\{5, 13\}$, not $\{5, 10\}$.
- **Machine-checked counterexamples**: `erratum_two_carefree_n_tau` and
  `erratum_M_III_ten_vs_thirteen` in `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `isTwoCarefreeZMod32`, `localModTwoFiber`, `nCarefreeCountPerB`,
  `typeResidues`, and `typeDensity` in `Papers/arxiv_2506_23766/CarefreeLocal.lean`.

---

### 4. Omission of Small Even-$a$ Type II Fields under `(i')–(iv')` with $8 \nmid m$

- **Location**: `Apr_14.tex:441, 613, 618–621, 1410`.
- **Source statement**: Section 3 introduces Funakura's normal form `(i)–(v)` requiring $c$ odd and
  $|a| \ge c$ when $a$ is odd (`Apr_14.tex:610–614`), then replaces it in Section 4 by `(i')–(iv')`
  requiring $|a| \ge c$ unconditionally while omitting "$c$ odd" (`Apr_14.tex:618–621`), and
  subsequently restricts to $8 \nmid m$ (`Apr_14.tex:1222`).
- **Note**: Every pure quartic field with $2 \parallel a$, $b$ odd, $c$ odd, and
  $|a| < c$ (such as $(a, b, c) = (2, 1, 3)$, $m = 54$, of Type II) satisfies `(i)–(v)` but fails
  $|a| \ge c$. Its dual representative under $m \mapsto m^3 / (bc^2)^4$ is $(3, 1, 2)$ ($m' = 24$),
  which satisfies $|a'| \ge c'$ but has $8 \mid 24$ (since $2 \mid c'$). Hence imposing both
  $|a| \ge c$ and $8 \nmid m$ omits the entire subfamily of even-$a$ Type II fields with $|a| < c$.
  Including those isomorphism classes with canonical ratio $\max(|a|/c, c/|a|) \in [R_1', R_1]$
  adds $1/8$ to the odd-$b$ Type II density (raising $1/4$ to $3/8$).
- **Machine-checked counterexample**: `erratum_typeII_small_even_a_omitted` in
  `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: Both `main_theorem_triples_Ioc` / `main_theorem_triples_closed` (for the
  `(i')–(iv')` $\wedge\; 8 \nmid m$ triple family) and `main_theorem_isoClasses_Ioc` /
  `main_theorem_isoClasses_closed` (for all pure quartic field isomorphism classes
  `PureQuarticIsoClass` via `funakuraNormalEquivIsoClass` and `typeIsoDensity`) are proved in
  `Papers/arxiv_2506_23766/MainTheorem.lean`.

---

### 5. Normal-Form Normalization in Theorem 1.3 (`shape complete invariant`)

- **Location**: `Apr_14.tex:361, 369, 416–422, 610–621`.
- **Source statement**: Theorem 1.3 (`Apr_14.tex:416–422`) states that for fourth-power-free
  integers $m_1, m_2$ with $\operatorname{sh}(K_{m_1}) = \operatorname{sh}(K_{m_2})$, either
  $m_1 = -m_2$ with $m_1 \equiv m_2 \equiv 2 \pmod 4$, or $m_1 = m_2$.
- **Note**: Without assuming Funakura normal form `(i)–(v)` (`IsFunakuraNormal`,
  `Apr_14.tex:610–614`), distinct fourth-power-free integers can generate isomorphic fields and hence
  share the same shape: for example, $m_1 = 2$ and $m_2 = 8$ satisfy $K_2 \cong K_8$ so
  $\operatorname{sh}(K_2) = \operatorname{sh}(K_8)$ while $2 \ne \pm 8$ (and square values like
  $m = 1, 4, 9$ or $m = -4$ fail $[K_m : \mathbb{Q}] = 4$). Moreover, under the Section 4
  normalization `(i')–(iv')` (`IsLargeACNormal`, $|a| \ge c$), $m_1 = 24$ and $m_2 = -24$ satisfy
  $\operatorname{sh}(K_{24}) = \operatorname{sh}(K_{-24})$ and $m_1 = -m_2$, yet
  $24 \equiv 0 \not\equiv 2 \pmod 4$. Under `IsFunakuraNormal`, Theorem 1.3 holds verbatim as an
  if-and-only-if characterization.
- **Machine-checked counterexample**: `Papers.arxiv_2506_23766.erratum_theorem13_unnormalized`
  in `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `shape_pureQuarticField_eq_iff` and `shape_complete_invariant` in
  `Papers/arxiv_2506_23766/ShapeCompleteInvariant.lean`.

---

### 6. Step-Function Integral vs $\psi$ and Box Boundary Conventions

- **Location**: `Apr_14.tex:434–437, 449, 1111, 1120, 1414–1426`.
- **Source statement**:
  1. `Apr_14.tex:1120` evaluates $\int_1^{R_2} \int_1^{\sqrt{R_1}} \frac{\alpha(\lfloor x_2 \rfloor)}{x_1}\,dx_1\,dx_2 = \frac{1}{2}\log R_1 \cdot \psi(R_2)$
     with Lebesgue measure $dx_2$, and `Apr_14.tex:435–437` uses half-open intervals
     $[R_1', R_1) \times [R_2', R_2)$ while writing $\psi_*(R_2) - \psi_*(R_2')$ in `Apr_14.tex:447`.
  2. `Apr_14.tex:1414–1426` decomposes the rectangle by inclusion–exclusion of four closed
     rectangles $[1, R_1] \times [1, R_2]$, $[1, R_1] \times [1, R_2']$, $[1, R_1'] \times [1, R_2]$,
     and $[1, R_1'] \times [1, R_2']$.
- **Note**:
  1. For Lebesgue measure on $x_2$, a step function $x_2 \mapsto w(\lfloor x_2 \rfloor)$ satisfies
     $\int_1^n w(\lfloor x_2 \rfloor)\,dx_2 = \sum_{k=1}^{n-1} w(k)$ (omitting $k = n$) rather than
     $\sum_{k=1}^n w(k)$, and over $[3/2, 5/2]$ gives $(w(1) + w(2))/2 \ne w(2)$. By contrast,
     Theorem 1.4 (`Apr_14.tex:434, 449`) defines the genuine Dirac-sum product measure
     $\hat{\mu} = \frac{dx_1}{x_1} \otimes \sum_n \alpha(n)\delta_n(x_2)$, which yields
     $\psi_*(R_2) - \psi_*(R_2')$ over the half-open-$b$ box $(R_2', R_2]$ (not $[R_2', R_2)$).
  2. Because the $b$-coordinate is discrete with positive point mass at every squarefree integer
     $b$, subtracting $[1, R_2']$ from $[1, R_2]$ removes the integer boundary $b = R_2'$ when
     $R_2' \in \mathbb{Z}$ (in particular at $R_2' = 1$, where $\psi_*(R_2) - \psi_*(1)$ omits
     $b = 1$).
- **Machine-checked counterexamples**: `erratum_integral_vs_sum_psi` and
  `erratum_closed_rectangle_inclusion_exclusion` in `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `hatMu` (`muX1.prod muAlpha`) and exact 2D integral identities in
  `TorusMeasure.lean`; `integral_step_natFloor` / `integral_wTorus_step_weight` in
  `TorusOrbits.lean`; `MainTheorem.lean` proves both the half-open-$b$ rectangle theorem
  (`[R₁', R₁] × (R₂', R₂]`, matching $\psi_*(R_2) - \psi_*(R_2')$ and `hatMu`) and the
  closed-rectangle theorem (`[R₁', R₁] × [R₂', R₂]`, yielding
  $\sum_{b = \lceil R_2' \rceil}^{\lfloor R_2 \rfloor} M_*(b)\alpha(b)$).

---

### 7. Gram-Matrix Entries, Shape-Matrix Slot Order, and Matrix Conventions

- **Location**: `Apr_14.tex:293, 402–411, 470, 493–495, 607, 671, 724, 757, 770, 882, 939, 1034, 1077–1084`.
- **Source statement & discrepancies**:
  1. **Diagonal slot order, $j(1)$-mixing, and $5$ vs $10$ orbits (`Apr_14.tex:402–411, 1077–1084`)**:
     The displayed matrix conjugates $\operatorname{diag}(1, \sqrt{c/|a|}, 1/b, \sqrt{|a|/c})$ by
     $C_*$. However, $C_*$ is written in the basis order $(1, \alpha, \beta, \gamma)$, whose scaled
     squared norms are $(1, 1/b, \sqrt{c/|a|}, \sqrt{|a|/c})$ (slots 2 and 3 are swapped relative
     to $C_*$). Moreover, the $(4, 1)$ entry of $C_{\mathrm{I}}$ is $ab/4 \ne 0$, so forming the
     $4 \times 4$ product mixes $j(1)$ into the bottom-right entry; projecting to the orthogonal
     complement of $j(1)$ acts directly via the lower-right $3 \times 3$ block $C_{*,3}$ on
     $\operatorname{diag}(1/b, \sqrt{c/|a|}, \sqrt{|a|/c})$. Furthermore, $C_{\mathrm{I},3}$ and
     $C_{\mathrm{V},3}$ depend on $b$; eliminating this $b$-dependence in $\mathcal{S}_3$ requires
     explicit $\operatorname{GL}_3(\mathbb{Z}) \times \operatorname{GO}_3(\mathbb{R})$
     equivalences (proved in `TorusOrbits.lean`), and since $\mathcal{P}_{\ast,+}$ and
     $\mathcal{P}_{\ast,-}$ coincide, there are $5$ torus orbits (one per `QuarticType`, matching
     Abstract `Apr_14.tex:293` and `L1034`) rather than $10$ (`L411, L470`).
  2. **Gram-matrix `(4, 4)` entries (`Apr_14.tex:757, 882, 939`)**:
     - Type I (`Apr_14.tex:757, 763, 803, 815`): printed as
       $(ab^2 + b|\alpha|^2 + b^2|\beta|^2 + |\gamma|^2)/4$ instead of
       $(a^2 b^2 + |\alpha|^2 + b^2|\beta|^2 + |\gamma|^2)/4$.
     - Type IV (`Apr_14.tex:882, 889, 925`): printed as $|\gamma|^2$ instead of
       $|\beta|^2 + |\gamma|^2$.
     - Type V (`Apr_14.tex:939, 949, 985`): printed as
       $|\alpha|^2 + \frac{b^2}{64}|\beta|^2 + \frac{1}{4}|\gamma|^2$ instead of
       $|\alpha|^2 + \frac{b^2}{16}|\beta|^2 + \frac{1}{4}|\gamma|^2$.
  3. **Notation / typographical slips**:
     - `Apr_14.tex:493–495` writes $M \mapsto |\det M|^{-2/r} M^T M$ and
       $\operatorname{Gr}(\lambda M \cdot \Lambda) = \lambda^2 M^T \operatorname{Gr}(\Lambda) M$
       for the left-row basis convention of `Apr_14.tex:489` (which satisfies $M M^T$ and
       $M \operatorname{Gr}(\Lambda) M^T$, matching `Apr_14.tex:503` and Proposition 3.8).
     - `Apr_14.tex:607` prints $m = abc^3$ for $m = ab^2c^3$.
     - `Apr_14.tex:671` defines $\tau_1(\beta) = i\beta$, $\tau_2(\beta) = -\beta$ while
       `Apr_14.tex:724` evaluates on $(\beta, i\beta, -i\bar\beta, \bar\beta)$ (for $m < 0$,
       $\bar\beta = -i\beta$ so all four embeddings are $\{i^k \beta\}_{k=0}^3$, formalized cleanly
       in `GramMatrices.lean`).
     - `Apr_14.tex:770` writes $C_{\mathrm{II}} :=$ in the proof of Proposition 3.4 for
       $C_{\mathrm{I}}$.
- **Machine-checked counterexamples**: `erratum_gram_entries` (on the genuine Funakura-normal pure
  quartic fields `K_{-63}` of Type I, `K_{12}` of Type IV, and `K_{28}` of Type V) and
  `erratum_shape_matrix_slot_order` (on `K_{-63}`, `(a, b, c) = (-7, 3, 1)`) in
  `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `gram_funakuraBasisVec_I`, `gram_funakuraBasisVec_IV`,
  `gram_funakuraBasisVec_V`, `gram_traceZero_funakuraBasisVec_eq_smul_torus` (`GramMatrices.lean`),
  `shape_pureQuarticField_eq_canonicalTorusShape` (`TorusOrbits.lean`), and
  `NumberField.normalizeMatrix` / `NumberField.gram_mulVec` (`LatticeShape.lean`).

---

### 8. Proof-Step Error Exponent in Proposition 4.4

- **Location**: `Apr_14.tex:1210` (proof of Proposition 4.4).
- **Source statement**: The last display of the proof writes the bound
  $\left|\#\mathcal{R}_{\mathbb{Z}^3}(N, R_1, R_2) - \frac{N}{2}\left(\sum_{b=1}^{\lfloor R_2 \rfloor} b^{-2/3}\right)\log R_1\right| \le C R_1 \sqrt{R_2}\sqrt{N}$.
- **Note**: Summing the per-$b$ Lipschitz error $O(R_1 \sqrt{N / b^{2/3}}) = O(R_1 b^{-1/3}\sqrt{N})$
  over $1 \le b \le \lfloor R_2 \rfloor$ yields $\sum_{b=1}^{\lfloor R_2 \rfloor} b^{-1/3} = \Theta(R_2^{2/3})$
  rather than $O(\sqrt{R_2})$ (so the uniform $R_2$-dependence is $R_2^{2/3}$, not $\sqrt{R_2}$).
  The statement of Proposition 4.4 itself ($O_{R_1, R_2}(\sqrt{N})$ for fixed $R_1, R_2$) is
  unaffected and holds as stated.
- **Machine-checked counterexample**: `Papers.arxiv_2506_23766.erratum_prop44_error_exponent` in
  `Papers/arxiv_2506_23766/Errata.lean`.
- **Formalization**: `abs_rLattice_ncard_sub_le`, `abs_rLattice_ncard_sub_le_of_le`, and
  `isBigO_rLattice_ncard_sub` in `Papers/arxiv_2506_23766/LatticeCount.lean`.

## Module Structure

### Supporting `PaperLib` Modules

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumberTheory/NumberField/LatticeShape.lean` | Lattice shape space `ShapeSpace r := GL_r(ℤ) \ GL_r(ℝ) / GO_r(ℝ)`, normalized positive-definite matrices `NormPosDefMatrix r`, bijection `ShapeSpace r ≃ NormPosDefQuotient r`, rank-2 upper half-plane correspondence `NormPosDefMatrix 2 ≃ ℍ`, rank-3 Minkowski/Iwasawa inequalities `(FD1)`–`(FD2)`, trace-zero lattice `traceZeroSubmodule K`, and isomorphism-invariant `NumberField.shape K`. |
| `PaperLib/Geometry/Euclidean/LipschitzPrinciple.lean` | Planar Lipschitz principle `EuclideanGeometry.lipschitzPrinciple_ncard` (bound `4(L + 1)` via half-open unit squares and bounded-variation boundary coverings). |

### Paper Modules (`namespace Papers.arxiv_2506_23766`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2506_23766/Defs.lean` | Five Funakura congruence types `QuarticType`, normal forms `IsTripleNorm` / `IsFunakuraNormal` / `IsLargeACNormal`, irreducibility of `X^4 - m`, `PureQuarticField m`, generators `α, β, γ`, matrices `changeMatrix` / `changeMatrixThree`, basis vectors `funakuraBasisVec`, and discriminant `2`-exponents `discTwoExp`. |
| `Papers/arxiv_2506_23766/FunakuraOrder.lean` | Construction of the Funakura order `funakuraOrder` inside `𝓞 (PureQuarticField m)`, integrality of `funakuraBasisVec`, and discriminant of the Funakura basis. |
| `Papers/arxiv_2506_23766/IntegralBasisMod2.lean` | Characteristic polynomial divisibility criteria and proof that `2` does not divide the index `[𝓞 K_m : O_*]`. |
| `Papers/arxiv_2506_23766/IntegralBasis.lean` | Odd-prime index exclusion, maximality `funakuraOrder_eq_maximal`, Funakura's integral basis theorem (`ringOfIntegers_span_funakuraBasis_eq_top`), `funakuraIntegralBasis`, and discriminant formula (`discr_pureQuarticField_of_isFunakuraNormal`). |
| `Papers/arxiv_2506_23766/GramMatrices.lean` | Complex embeddings `quarticEmbed`, Minkowski Gram matrices `gram_funakuraBasisVec` and explicit `P_{I..V, ±}`, and the `3 × 3` trace-zero projection Gram matrix `gram_traceZero_funakuraBasisVec_eq_smul_torus`. |
| `Papers/arxiv_2506_23766/TorusOrbits.lean` | Identification of `NumberField.shape (PureQuarticField m)` with `torusShape` and `GL_3(ℤ) × GO_3(ℝ)` reduction of `b`-dependence in Types I and V (`shape_pureQuarticField_eq_canonicalTorusShape`), torus locus `canonicalTorusOrbit`, and step-weight integrals on `W(R₁, R₂)`. |
| `Papers/arxiv_2506_23766/PureQuarticIso.lean` | Factorization uniqueness (`tripleValue_inj_of_isTripleNorm`), swap involution (`swapTriple`, `pureQuarticField_ringEquiv_swap`), complete field isomorphism classification (`pureQuarticField_ringEquiv_iff`), and bijection `funakuraNormalEquivIsoClass` with `PureQuarticIsoClass`. |
| `Papers/arxiv_2506_23766/ShapeOrbitInjectivity.lean` | Orbit separation and parameter injectivity (`orbit_disjoint_and_params_eq_of_canonicalTorusShape_eq`): `GL_3(ℤ)` torus-gram splitting, `(1, √d)` linear independence, and `2 × 2` Diophantine reduction on `ShapeSpace 3`. |
| `Papers/arxiv_2506_23766/ShapeCompleteInvariant.lean` | Theorem 1.3 (`shape_pureQuarticField_eq_iff`, `shape_complete_invariant`, `shape_complete_invariant_isoClass`): proof that `sh(K_{m₁}) = sh(K_{m₂})` iff `m₁ = m₂` or `m₁ = -m₂ ≡ 2 (mod 4)` for Funakura normal forms, together with non-vacuity witnesses (`m = ±2, ±54, ±5`). |
| `Papers/arxiv_2506_23766/LatticeCount.lean` | Regions `rRegion`, `sRegion`, `sRegionClosed`, exact area (`volume_real_sRegion`), boundary-length curve (`lipschitz_sRegion`), translated Lipschitz bound (`abs_sLattice_shifted_ncard_sub_le`), `rLattice` count (`abs_rLattice_ncard_sub_le`), and general 2D hyperbola ratio upper bound (`card_sGenLattice_le`). |
| `Papers/arxiv_2506_23766/CarefreeLocal.lean` | Carefree predicates (`IsPrimeCarefree`, `IsNCarefree`, `IsCarefree`), prime-square local sets and fiber counts (`card_localPrimeCarefree`, `card_localPrimeFiber_of_not_dvd`), `2`-adic mod-32 fibers and Funakura type densities (`typeDensity`), CRT fiber decomposition (`card_omegaFiber_eq`, `card_omegaFiber_div_eq`), weights `alphaTrue` / `psiTrue`, and convergence/positivity of `carefreeEulerOdd`. |
| `Papers/arxiv_2506_23766/TorusMeasure.lean` | Explicit 2D product measure `hatMu := muX1.prod muAlpha` (`(dx₁ / x₁) ⊗ ∑_{n ≥ 1} α(n) δ_n`) and exact 2D box integrals (`integral_hatMu_typeDensity_Ico_Ioc`, `integral_hatMu_typeDensity_Ioc_Ioc`, `integral_hatMu_typeDensity_Icc_Ioc`). |
| `Papers/arxiv_2506_23766/CarefreeSieve.lean` | Truncated sieve asymptotic (`abs_nCarefreeTripleSet_ncard_sub_le`), prime-bad upper bound and vanishing cutoff (`card_primeBadTripleSet_le`, `primeBadTripleSet_eq_empty_of_gt`), tail union estimate via Chebyshev's prime counting bound (`eventually_tailBadUnion_div_le`), and carefree triple density (`tendsto_carefreeTripleSet_div`). |
| `Papers/arxiv_2506_23766/CarefreeBoxes.lean` | Non-strict `≤ N` threshold `carefreeTripleSetLe`, ratio strip `carefreeStripSet`, and box inclusion–exclusion asymptotics `carefreeBoxSetIoc` and `carefreeBoxSetClosed` (`tendsto_carefreeBoxSetIoc_div`, `tendsto_carefreeBoxSetClosed_div`). |
| `Papers/arxiv_2506_23766/MainTheorem.lean` | Theorem 1.4 for normal-form triples (`main_theorem_triples_Ioc`, `main_theorem_triples_closed`) and isomorphism classes (`main_theorem_isoClasses_Ioc`, `main_theorem_isoClasses_closed`), genuine 2D `hatMu` integral formulations (`integral_ratio_mul_psi_eq`, `main_theorem_triples_Ioc_hatMu`, `main_theorem_triples_Ico_Ioc_hatMu`, `main_theorem_triples_closed_hatMu`, `main_theorem_isoClasses_Ioc_hatMu`, `main_theorem_isoClasses_Ico_Ioc_hatMu`, `main_theorem_isoClasses_closed_hatMu`), and torus-orbit membership (`mem_canonicalTorusOrbit_of_mem_countingTripleSetIoc`). |
| `Papers/arxiv_2506_23766/Errata.lean` | Machine-checked counterexamples backing `## Formalization Notes`. |

## Source-to-Lean Correspondence

| Source item (`Apr_14.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| §1.2 Theorem 1.3 (`shape complete invariant`, L416–422, L1033–1060) | `orbit_disjoint_and_params_eq_of_canonicalTorusShape_eq`, `shape_pureQuarticField_eq_iff`, `shape_complete_invariant`, `shape_complete_invariant_isoClass` | Faithful under `IsFunakuraNormal` (`## Formalization Notes` #5) |
| §1.2 Theorem 1.4 (`Main theorem`, L434–467, L1409–1427) | `main_theorem_triples_Ioc`, `main_theorem_triples_closed`, `main_theorem_isoClasses_Ioc`, `main_theorem_isoClasses_closed`, `hatMu`, `integral_ratio_mul_psi_eq`, `main_theorem_triples_Ioc_hatMu`, `main_theorem_triples_Ico_Ioc_hatMu`, `main_theorem_isoClasses_Ioc_hatMu`, `main_theorem_isoClasses_Ico_Ioc_hatMu` | Amended constants/domain (`## Formalization Notes` #1–#4, #6) |
| §2 Definition of lattice shape & `H_r`, `H_2 ≃ ℍ`, `(FD1)`–`(FD2)` (L483–572) | `NumberField.ShapeSpace`, `NumberField.shapeSpaceEquivNormPosDefQuotient`, `NumberField.normPosDefTwoEquivUpperHalfPlane`, `NumberField.iwasawaReduced3_fd` | Faithful (left-row convention, `## Formalization Notes` #7) |
| §2 Definition of number field shape `sh_K` (L595–601) | `NumberField.traceZeroSubmodule`, `NumberField.shape`, `NumberField.shape_eq_gramShape_of_integralBasis`, `NumberField.shape_eq_of_ringEquiv` | Faithful |
| §3 Theorem 3.1 (Funakura integral basis, L632–656) | `ringOfIntegers_span_funakuraBasis_eq_top`, `funakuraIntegralBasis` | Faithful |
| §3 Corollary 3.2 (Funakura discriminant, L658–668) | `discr_pureQuarticField_of_isFunakuraNormal` | Faithful |
| §3 Proposition 3.3 (Gram matrix `P_{II,±}`, L678–745) | `gram_basisIIVec`, `gram_funakuraBasisVec` | Faithful |
| §3 Proposition 3.4 (Gram matrix `P_{I,±}`, L749–818) | `gram_funakuraBasisVec_I` | Repaired `(4,4)` entry (`## Formalization Notes` #7) |
| §3 Proposition 3.5 (Gram matrix `P_{III,±}`, L821–871) | `gram_funakuraBasisVec_III` | Faithful |
| §3 Proposition 3.6 (Gram matrix `P_{IV,±}`, L873–928) | `gram_funakuraBasisVec_IV` | Repaired `(4,4)` entry (`## Formalization Notes` #7) |
| §3 Proposition 3.7 (Gram matrix `P_{V,±}`, L930–988) | `gram_funakuraBasisVec_V` | Repaired `(4,4)` entry (`## Formalization Notes` #7) |
| §3 Proposition 3.8 (`P_{*,±} = C_* P_{II,±} C_*ᵀ`, L992–1031) | `gram_funakuraBasisVec`, `gram_traceZero_funakuraBasisVec_eq_smul_torus`, `shape_pureQuarticField_eq_canonicalTorusShape` | Faithful (with slot-order & `b`-reduction repair, `## Formalization Notes` #7) |
| §4 Lemma 4.1 (Lipschitz Principle, L1088–1093) | `EuclideanGeometry.lipschitzPrinciple_ncard`, `EuclideanGeometry.lipschitzPrinciple_ncard_of_isClosed` | Faithful |
| §4 Lemma 4.2 (Area of `S(M, R)`, L1147–1175) | `volume_real_sRegion` | Faithful |
| §4 Lemma 4.3 (Boundary length of `S(M, R)`, L1176–1197) | `eVariationOn_sBoundaryCurve_le`, `lipschitz_sRegion` | Faithful |
| §4 Proposition 4.4 (`#R_{ℤ³}(N, R₁, R₂)`, L1199–1211) | `abs_rLattice_ncard_sub_le`, `abs_rLattice_ncard_sub_le_of_le`, `isBigO_rLattice_ncard_sub` | Faithful (proof-step `√R₂` note in `## Formalization Notes` #8) |
| §4 Definition 4.6 (Carefree triples, L1215–1237) | `IsPrimeCarefree`, `IsNCarefree`, `IsCarefree`, `isCarefree_iff_forall_prime`, `localModTwoFiber`, `nCarefreeCountPerB` | Repaired `2`-carefree condition (`## Formalization Notes` #3) |
| §4 Lemma 4.7 (`#A_ℓ`, L1239–1276) | `card_localPrimeCarefree`, `density_localPrimeCarefree`, `card_localPrimeFiber_of_not_dvd` | Faithful (`## Formalization Notes` #2) |
| §4 Proposition 4.8 (`#C_n^τ(N, R₁, R₂)`, L1278–1317) | `abs_nCarefreeTripleSet_ncard_sub_le`, `tendsto_nCarefreeTripleSet_div` | Repaired odd-prime & `2`-adic factors (`## Formalization Notes` #2, #3) |
| §4 Lemma 4.9 (`#C_ℓ'(N, R₁, R₂)`, L1320–1360) | `card_primeBadTripleSet_le`, `primeBadTripleSet_eq_empty_of_gt` | Faithful |
| §4 Lemma 4.10 (`#D_Y(N, R₁, R₂)`, L1362–1370) | `card_tailBadUnion_le`, `eventually_tailBadUnion_div_le` | Faithful |
| §4 Proposition 4.11 (`lim #C^τ / N`, L1372–1403) | `tendsto_carefreeTripleSet_div` | Repaired Euler constant & `alphaTrue` (`## Formalization Notes` #2, #3) |
| §3–§4 Field isomorphism classification (L606–621, L1410) | `tripleValue_inj_of_isTripleNorm`, `pureQuarticField_ringEquiv_iff`, `funakuraNormalEquivIsoClass` | Faithful |
