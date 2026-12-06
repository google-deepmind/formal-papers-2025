# Nagell–Lutz Theorem for Imaginary Quadratic Fields and Class Groups (`arXiv:2509.07524v2`)

Lean 4 formalization of Leena Mondal, Amrutha Chalil, and Kalyan Banerjee, *Nagell-Lutz Theorem
for Imaginary Quadratic Fields and class groups of quadratic fields* (`arXiv:2509.07524v2`).

**Scope and status**: All sound definitions, denominator-clearing remarks, intermediate lemmas,
the integral-coordinate `Proposition` over $\mathcal{O}_K$ across all nine class-number-one
imaginary quadratic fields $K = \mathbb{Q}(\sqrt{D})$
($D \in \{-1, -2, -3, -7, -11, -19, -43, -67, -163\}$), the $\mathbb{Z}[\sqrt{D}]$-integrality
theorem restricted to $D \in \{-1, -2\}$, and the class-group homomorphism and
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ subgroup theorem (`Theorem 2` /
`Theorem 5`) are formally proved, together with local repairs for divisibility, secant slopes,
and the subgroup structure on the transformed curve. Because the $\mathbb{Z}[\sqrt{D}]$ claims
for non-$2$-torsion points over $D \equiv 1 \pmod 4$ (`Claim`, `Theorem 3` / `\label{thm1}` on
$D \in \{-3, -7, -11\}$, `Theorem 4` / `\label{thm2}`, and `Theorem 1` / `\label{main thm}` on
$D \equiv 1 \pmod 4$) and the Subsection 3.1 claim of $\mathbb{Z}/3\mathbb{Z}$ /
$\mathbb{Z}/6\mathbb{Z}$ torsion subgroups on $y^2 = x^3 + (a + i b) x$ over $\mathbb{Q}(i)$ are
false under the stated hypotheses, this formalization provides formal disproofs of those claims
under all standing and local hypotheses and omits any further claims strictly depending on them.

## Source & Attribution

- **Title**: *Nagell-Lutz Theorem for Imaginary Quadratic Fields and class groups of quadratic fields*
- **Author(s)**: Leena Mondal, Amrutha Chalil, Kalyan Banerjee
- **Copyright**: Copyright © 2025 Leena Mondal, Amrutha Chalil, Kalyan Banerjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07524 (`arXiv:2509.07524v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

All disproofs below retain all standing and local hypotheses of `arXiv:2509.07524v2` (including
the v2 non-$2$-torsion guard `addOrderOf P ≠ 2` on the Nagell–Lutz claims) and rely exclusively
on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. $\mathbb{Z}[\sqrt{D}]$-Integrality Claims for $D \equiv 1 \pmod 4$

For every radicand $D = -d$ with $d \in \{3, 7, 11, 19, 43, 67, 163\}$ ($D \equiv 1 \pmod 4$),
setting $\alpha = \frac{1 + \sqrt{-d}}{2} \in \mathcal{O}_K \setminus \mathbb{Z}[\sqrt{-d}]$
and $z = \alpha^2 = \alpha - \frac{1 + d}{4}$, the elliptic curve
$$E_d : y^2 = x^3 + (6z - 27z^2)x + (z - 18z^2 + 54z^3)$$
has coefficients $A, B \in \mathcal{O}_K$, nonzero discriminant $\Delta = -432 z^2 (1 - 4z) \neq 0$,
and the non-$2$-torsion ($3$-torsion, `addOrderOf = 3`) point $P_d = (3z, \alpha)$ with both
$x = 3z \notin \mathbb{Z}[\sqrt{-d}]$ and $y = \alpha \notin \mathbb{Z}[\sqrt{-d}]$.

- `Claim` (`main.tex:420`, `arXiv:2509.07524v2`): Disproved by
  `Papers.arxiv_2509_07524.claim_disproof` (with pointwise order-$3$ counterexamples for every
  $d \in \{3, 7, 11\}$ in `Papers.arxiv_2509_07524.claim_counterexample_forall`). See
  `## Formalization Notes`.
- `Theorem 3` (`\label{thm1}`, `main.tex:491-493`, `arXiv:2509.07524v2`): Disproved across
  $D \in \{-1, -2, -3, -7, -11\}$ by `Papers.arxiv_2509_07524.thm1_disproof` (holds when
  restricted to $D \in \{-1, -2\}$ in `Papers.arxiv_2509_07524.extendedNagellLutz_modFourNeOne`).
  See `## Formalization Notes`.
- `Theorem 4` (`\label{thm2}`, `main.tex:762-764`, `arXiv:2509.07524v2`): Disproved across
  $D \in \{-19, -43, -67, -163\}$ by `Papers.arxiv_2509_07524.thm2_disproof` (with pointwise
  order-$3$ counterexamples for every $d \in \{19, 43, 67, 163\}$ in
  `Papers.arxiv_2509_07524.thm2_counterexample_forall`). See `## Formalization Notes`.
- `Theorem 1` (`\label{main thm}`, Extended Nagell-Lutz Theorem, `main.tex:132-134`,
  `arXiv:2509.07524v2`): Disproved across all nine class-number-one imaginary quadratic fields by
  `Papers.arxiv_2509_07524.main_thm_disproof` (with pointwise order-$3$ counterexamples for all
  seven radicands $d \in \{3, 7, 11, 19, 43, 67, 163\}$ in
  `Papers.arxiv_2509_07524.main_thm_counterexample_forall`; sound over $\mathcal{O}_K$ in
  `Papers.arxiv_2509_07524.torsion_mem_ringOfIntegers` and over $\mathbb{Z}[\sqrt{D}]$ for
  $D \in \{-1, -2\}$ in `Papers.arxiv_2509_07524.extendedNagellLutz_modFourNeOne`). See
  `## Formalization Notes`.

### 2. Subsection 3.1 Torsion Claim over $\mathbb{Q}(i)$

- `Subsection 3.1` (`main.tex:817-930`, specifically `main.tex:924, 929`, `arXiv:2509.07524v2`):
  The claim that $E : y^2 = x^3 + (a + i b) x$ ($a^2 + b^2 = p$ prime) over $\mathbb{Q}(i)$ has
  a $\mathbb{Z}/3\mathbb{Z}$ (hence $\mathbb{Z}/6\mathbb{Z}$) torsion subgroup is disproved for
  every nonzero $c \in \mathbb{Q}(i)$ by
  `Papers.arxiv_2509_07524.subsection31_no_three_torsion`,
  `Papers.arxiv_2509_07524.subsection31_no_zmod3_subgroup`,
  `Papers.arxiv_2509_07524.subsection31_no_zmod6_subgroup`,
  `Papers.arxiv_2509_07524.subsection31_disproof_forall`, and
  `Papers.arxiv_2509_07524.subsection31_disproof_specific`. See `## Formalization Notes`.

**Standing-hypothesis non-vacuity**: Joint satisfiability of all standing and local hypotheses
(including the v2 non-$2$-torsion condition `addOrderOf P ≠ 2` across all nine Heegner fields) is
witnessed by `Papers.arxiv_2509_07524.standing_hypotheses_nonvacuous`,
`Papers.arxiv_2509_07524.standing_hypotheses_nonvacuous_forall`,
`Papers.arxiv_2509_07524.subsection31_disproof_specific`, and
`Papers.arxiv_2509_07524.theorem5_standing_hypotheses_nonvacuous`.

**Omitted downstream results (depend on refuted `Claim`, `Theorem 3`, `Theorem 4`, `Theorem 1`, `Subsection 3.1`)**: None beyond the refuted $\mathbb{Z}[\sqrt{D}]$ assertions for $D \in \{-3, -7, -11, -19, -43, -67, -163\}$ and the refuted Subsection 3.1 $\mathbb{Z}/3\mathbb{Z}$ and $\mathbb{Z}/6\mathbb{Z}$ torsion assertions themselves (`Theorem 2` / `Theorem 5` in Section 4 is true and is proved unconditionally in `ClassGroupHom.lean`).

## Formalization Notes

Formalization notes and statement discrepancies observed against the compiled LaTeX source
`main.tex` (`arXiv:2509.07524v2`, Leena Mondal, Amrutha Chalil, and Kalyan Banerjee, *Nagell-Lutz
Theorem for Imaginary Quadratic Fields and class groups of quadratic fields*). All counterexample,
disproof, non-vacuity, and repair theorems listed below are verified in Lean 4 solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Statement Discrepancies Refuting Key Claims

1. **`Claim` (`main.tex:420`, proof `main.tex:421-489`, `arXiv:2509.07524v2`) — False for all `D ∈ {-3, -7, -11}`**
   - **Statement**: Claims that for $D \in \{-3, -7, -11\}$, any finite-order point $(x, y)$ on
     $E : y^2 = x^3 + Ax + B$ ($A, B \in \mathcal{O}_K$) that is not a $2$-torsion point defined
     over $\mathbb{Q}(\sqrt{D})$ satisfies $x, y \in \mathbb{Z}[\sqrt{D}]$.
   - **Note**: Even with the v2 non-$2$-torsion exclusion, the claim remains false for every
     $d \in \{3, 7, 11\}$. Letting $\alpha = \frac{1+\sqrt{-d}}{2} \in
     \mathcal{O}_K \setminus \mathbb{Z}[\sqrt{-d}]$ and $z = \alpha^2 = \alpha - \frac{1+d}{4}$,
     the elliptic curve $E_d : y^2 = x^3 + (6z - 27z^2)x + (z - 18z^2 + 54z^3)$ has coefficients in
     $\mathcal{O}_K$, nonzero discriminant $\Delta = -432 z^2 (1 - 4z) \neq 0$, and the exact
     order-$3$ (hence non-$2$-torsion) point $P_d = (3z, \alpha)$ with neither coordinate in
     $\mathbb{Z}[\sqrt{-d}]$. In the proof (`main.tex:421-489`), line 435 omits $B$ and contains
     expansion misprints, and lines 472–487 turn the nonzero discriminant condition
     $0 \neq 4A^3 + 27B^2$ into a congruence $\equiv 0 \pmod 4$ to deduce that $A_2$ is even.
     On $E_d$, with $k = (1 + d)/4$, expanding $A = 6z - 27z^2$ in $\{1, \alpha\}$ gives
     $A = (21k - 27k^2) + (54k - 21)\alpha$, so $A_2 = 54k - 21$ is odd and $y = \alpha$ has odd
     $\alpha$-coefficient $1$. (For completeness, `integral_coeff_two_torsion_counterexample` also
     records the rational-integer $2$-torsion curve $y^2 = x^3 + (k - 1)x + k$ with $(\alpha, 0)$,
     illustrating why v2 added the $2$-torsion exclusion alongside the authors' own Remark at
     `main.tex:494-497`.)
   - **Lean verification**: `Papers.arxiv_2509_07524.claim_counterexample_forall`,
     `Papers.arxiv_2509_07524.claim_disproof`,
     `Papers.arxiv_2509_07524.standing_hypotheses_nonvacuous`, and
     `Papers.arxiv_2509_07524.standing_hypotheses_nonvacuous_forall`.

2. **`Theorem 3` (`\label{thm1}`, `main.tex:491-493`, `arXiv:2509.07524v2`) — False for `D ∈ {-3, -7, -11}`; true for `D ∈ {-1, -2}`**
   - **Statement**: Claims $x, y \in \mathbb{Z}[\sqrt{D}]$ for non-$2$-torsion finite-order points
     across all five Euclidean Heegner radicands $D \in \{-1, -2, -3, -7, -11\}$.
   - **Note**: Fails on $D \in \{-3, -7, -11\}$ by the order-$3$ family $E_d$ above; holds when
     restricted to $D \in \{-1, -2\}$, where $\mathcal{O}_K = \mathbb{Z}[\sqrt{D}]$.
   - **Lean verification**: Disproved as stated by `Papers.arxiv_2509_07524.thm1_disproof`;
     sound restriction proved in `Papers.arxiv_2509_07524.extendedNagellLutz_modFourNeOne`.

3. **`Theorem 4` (`\label{thm2}`, `main.tex:762-764`, `arXiv:2509.07524v2`) — False for all `D ∈ {-19, -43, -67, -163}`**
   - **Statement**: Claims $x, y \in \mathbb{Z}[\sqrt{D}]$ for non-$2$-torsion finite-order points
     across all four non-Euclidean class-number-one imaginary quadratic fields
     $D \in \{-19, -43, -67, -163\}$.
   - **Note**: Line 760 establishes only $x, y \in \mathcal{O}_K = \mathbb{Z}[\frac{1+\sqrt{D}}{2}]$
     (`Proposition`, `main.tex:414-416`), not $x, y \in \mathbb{Z}[\sqrt{D}]$. The order-$3$ family
     $E_d$ applies verbatim to every $d \in \{19, 43, 67, 163\}$.
   - **Lean verification**: `Papers.arxiv_2509_07524.thm2_counterexample_forall` and
     `Papers.arxiv_2509_07524.thm2_disproof` (with $\mathcal{O}_K$-integrality proved in
     `Papers.arxiv_2509_07524.torsion_mem_ringOfIntegers`).

4. **`Theorem 1` (`\label{main thm}`, Extended Nagell-Lutz Theorem, `main.tex:132-134`, `arXiv:2509.07524v2`) — False for `D ≡ 1 (mod 4)`; true over `𝓞_K` and for `D ∈ {-1, -2}`**
   - **Statement**: Claims $x, y \in \mathbb{Z}[\sqrt{D}]$ for all non-$2$-torsion finite-order
     points on $E : y^2 = x^3 + Ax + B$ ($A, B \in \mathcal{O}_K$) over all nine class-number-one
     imaginary quadratic fields.
   - **Note**: False for all seven fields $D \in \{-3, -7, -11, -19, -43, -67, -163\}$ where
     $\mathcal{O}_K = \mathbb{Z}[\frac{1+\sqrt{D}}{2}] \supsetneq \mathbb{Z}[\sqrt{D}]$, as shown
     by `Papers.arxiv_2509_07524.main_thm_counterexample_forall` and
     `Papers.arxiv_2509_07524.main_thm_disproof`. The $\mathcal{O}_K$-integrality statement
     holds for all nine fields (`Papers.arxiv_2509_07524.torsion_mem_ringOfIntegers`), and the
     $\mathbb{Z}[\sqrt{D}]$ statement holds for $D \in \{-1, -2\}$
     (`Papers.arxiv_2509_07524.extendedNagellLutz_modFourNeOne`).

5. **`Subsection 3.1` (`main.tex:817-930`, `arXiv:2509.07524v2`) — Claimed `ℤ/3ℤ` and `ℤ/6ℤ` torsion on `y² = x³ + (a + ib)x` over `ℚ(i)` is false**
   - **Statement**: Subsection 3.1 analyzes $E : y^2 = x^3 + (a + i b) x$ over $\mathbb{Q}(i)$ with
     $a^2 + b^2 = p \equiv 1 \pmod 4$ prime and concludes (`main.tex:924, 929`) that $E(\mathbb{Q}(i))$
     contains a torsion subgroup isomorphic to $\mathbb{Z}/3\mathbb{Z}$ (and hence $\mathbb{Z}/6\mathbb{Z}$
     together with the $2$-torsion point $(0, 0)$).
   - **Note**: For any nonzero $c \in \mathbb{Q}(i)$, a nonzero $3$-torsion point $(x, y)$ on
     $y^2 = x^3 + c x$ satisfies $2 P = -P$ with $y \neq 0$, so the doubling formula gives
     $3 x^4 + 6 c x^2 - c^2 = 0$, equivalently $((3 x^2 + 3 c) / (2 c))^2 = 3$. Since $3$ is not a
     square in $\mathbb{Q}(i)$, no curve $y^2 = x^3 + c x$ ($c \neq 0$) has a $3$-torsion point over
     $\mathbb{Q}(i)$. In the source calculation (`main.tex:873-902`), the congruence solutions modulo
     $p$ do not yield actual points of norm $p^2$ on the curve.
   - **Lean verification**: `Papers.arxiv_2509_07524.not_isSquare_three_in_KField_one`,
     `Papers.arxiv_2509_07524.no_three_torsion_shortCurve_zero`,
     `Papers.arxiv_2509_07524.subsection31_no_three_torsion`,
     `Papers.arxiv_2509_07524.subsection31_no_zmod3_subgroup`,
     `Papers.arxiv_2509_07524.subsection31_no_zmod6_subgroup`,
     `Papers.arxiv_2509_07524.subsection31_disproof_forall`, and
     `Papers.arxiv_2509_07524.subsection31_disproof_specific`.

### 2. Repairable Statement & Proof Discrepancies

6. **Reversed ideal divisibility definition (`main.tex:507-509`)**
   - **Note**: Subsection 2.1 Definition writes "$\alpha$ is divisible by $\beta$, if
     $\beta \in \langle \alpha \rangle$" instead of $\alpha \in \langle \beta \rangle$. For example,
     $\alpha = 1, \beta = 2 \in \mathcal{O}_{\mathbb{Q}(\sqrt{-19})}$ satisfy $\beta \in \langle \alpha \rangle$
     but $\beta \nmid \alpha$.
   - **Lean verification**: Counterexample in `Papers.arxiv_2509_07524.def_non_ed_divisibility_counterexample`;
     canonical divisibility and ideal equivalence in `Papers.arxiv_2509_07524.StrongDvd` and
     `Papers.arxiv_2509_07524.dvd_iff_mem_span`.

7. **Secant slope formula and denominator guards (`Lemmas 5 & 11`, `main.tex:356-361`, `698-703`)**
   - **Note**: Both literal statements print $t_2^2 t_1 t_2 + t_1^2 + A s_2^2$ (missing `+`
     between $t_2^2$ and $t_1 t_2$; the proof at `main.tex:370, 712` writes $t_2^2 + t_1 t_2 + t_1^2 + A s_2^2$)
     and omit the distinctness condition $t_1 \neq t_2$ and non-vanishing denominator hypothesis
     $1 - A(s_1 + s_2)t_1 - B(s_2^2 + s_1 s_2 + s_1^2) \neq 0$ (which automatically holds in $E_1$
     but can fail elsewhere on $E'$).
   - **Lean verification**: Counterexamples in `Papers.arxiv_2509_07524.lemma5_literal_typo_counterexample`
     and `Papers.arxiv_2509_07524.lemma5_vanishing_denom_counterexample`; amended identities and
     $E_r$ valuation bounds in `Papers.arxiv_2509_07524.transformedCurve_secant_denom_mul_eq`,
     `transformedCurve_secant_slope_eq`, `transformedCurve_tangent_slope_eq_secant`, and
     `transformedCurve_line_coeffs_mem_pAdicVal`.

8. **Transformed-curve ambient group and cubic Vieta signs (`Lemmas 6 & 12`, `main.tex:382-400`, `725-749`)**
   - **Note**: Both statements assert that $E'_r = \phi(E_r)$ is a subgroup of
     $E'(\mathbb{Q}(\sqrt{D}))$, whereas $E'(\mathbb{Q}(\sqrt{D})) = \phi(E(\mathbb{Q}(\sqrt{D})) \setminus \{(x, 0)\})$
     is not closed under the elliptic-curve addition law whenever $E$ has nontrivial $2$-torsion
     (e.g., on $y^2 = x^3 + 4x$ over $\mathbb{Q}(i)$, $P = (2, 4)$ has $y \neq 0$ while $2P = (0, 0)$
     has $y = 0$). In addition, the proof displays (`main.tex:397, 746`) write $2 B \alpha^2 \beta$
     in place of $3 B \alpha^2 \beta$ (present at `main.tex:393, 742`).
   - **Lean verification**: Non-closure counterexample in
     `Papers.arxiv_2509_07524.lemma6_nonclosed_counterexample`; repaired subgroup structure and
     $5r$-adic congruence on $E_r$ ($1 \le r$) proved in
     `Papers.arxiv_2509_07524.filtrationE_add_spec`,
     `Papers.arxiv_2509_07524.filtrationE_addSubgroup`, and
     `Papers.arxiv_2509_07524.phi_image_filtrationE_group_closure`.

9. **Prime-divisible torsion order in `E₁` (`Remarks`, `main.tex:401-413`, `751-760`)**
   - **Note**: Line 403 assumes $p \nmid m$ (and line 404 has the typo $p \mid m$), leaving the
     case where the point order is divisible by $p$ unaddressed. In Lean, reducing a nontrivial
     torsion point in $E_1$ to prime order $q$ and using the uniform number-field bound
     $g_p(q) \le 2$ (`Papers.arxiv_2509_07524.pAdicVal_natPrime_le_two`) proves
     torsion-freeness of $E_1$ unconditionally for all primes $p$ (`Papers.arxiv_2509_07524.filtrationE_one_torsion_free`).

10. **Proof of `Theorem 2` / `Theorem 5` (`main.tex:138-142`, `936-993`, `arXiv:2509.07524v2`) — Theorem true; proof replaced by direct algebraic-number-theoretic argument**
    - **Note**: The proof in `main.tex:941-993` contains algebraic slips (e.g., `main.tex:950`
      omits the $a^2 + b^2 d$ term from $N(x^2 + a + b\sqrt{-d})$; `main.tex:960` writes $N(x)^2$
      instead of $N(x)^3$; `main.tex:964` writes $-c$ instead of $+c$; `main.tex:969-971` deduces
      $a = 1$ from $c^2(a + b\sqrt{-d}) = 1$ and asserts $E[2](\mathbb{Q}(\sqrt{-d})) \cong
      \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ unconditionally; and `main.tex:976`
      mixes $a = -2m^2$ with the theorem's $a = -2m$). Nevertheless, the theorem statement itself is
      **true** (even without assuming class number one for $\mathbb{Q}(\sqrt{-d})$ and for any
      $b \in \mathbb{Q}$): for every prime $p \equiv 1 \pmod 4$ with $p > 2m + 1$ (infinitely many
      by an elementary Euclid-style argument), $p \nmid 2m$ and the squarefree part of
      $-p^3 + 4mp = -p(p^2 - 4m)$ has the form $-p s$ with $s \ge 5$, $s \equiv 1 \pmod 4$, and
      $\gcd(p, s) = 1$, so the primes $2$ and $p$ ramify in $L = \mathbb{Q}(\sqrt{-p^3 + 4mp})$
      and their ramified prime ideals $\mathfrak{p}_2, \mathfrak{p}_p$ generate a subgroup
      $H \cong \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ in $\mathrm{Cl}(\mathcal{O}_L)$
      (verified directly via the quadratic norm form $a^2 + p s b^2$). Since the $2$-torsion
      subgroup $E[2](\mathbb{Q}(\sqrt{-d}))$ of $y^2 = x^3 + (-2m + b\sqrt{-d})x$ is always
      isomorphic to $\mathbb{Z}/2\mathbb{Z}$ or $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$,
      it embeds injectively into $H \le \mathrm{Cl}(\mathcal{O}_L)$.
    - **Lean verification**: `Papers.arxiv_2509_07524.twoTorsionSubgroup_shortCurve_embeds_zmod2_prod`,
      `Papers.arxiv_2509_07524.classGroup_LField_embeds_zmod2_prod`,
      `Papers.arxiv_2509_07524.theorem5_for_prime`,
      `Papers.arxiv_2509_07524.theorem5_classGroup_hom_and_subgroup`,
      `Papers.arxiv_2509_07524.theorem2_classGroup_hom_and_subgroup`, and
      `Papers.arxiv_2509_07524.theorem5_standing_hypotheses_nonvacuous`.

## Module Map

- [Papers/arxiv_2509_07524.lean](Papers/arxiv_2509_07524/) — Root module exporting all components.
- [Defs.lean](Papers/arxiv_2509_07524/Defs.lean) — Quadratic field model `KField d`, Heegner subsets, subring predicate
  `inZsqrtd`, half-integer element `halfGenElem d`, divisibility `StrongDvd`, denominator clearing
  `clearDenominators_shortCurve`, transformed curve `OnTransformedCurve`, birational map `phi`,
  `p`-adic valuation `pAdicVal`, and filtration `filtrationE`.
- [TransformedCurve.lean](Papers/arxiv_2509_07524/TransformedCurve.lean) — Lemmas 1–5 & 7–11: denominator symmetry and
  `(2q, 3q)` valuation pole orders, order-`2` torsion integrality, `E'` filtration criteria,
  vertical-line uniqueness and tangent non-vanishing, plus secant/tangent slope counterexamples and
  repairs.
- [Integrality.lean](Papers/arxiv_2509_07524/Integrality.lean) — Lemmas 6 & 12 (`E'` non-closure counterexample and
  `filtrationE_addSubgroup`), `5r`-adic congruence, uniform bound `g_p(q) ≤ 2` and torsion-freeness
  of `E₁`, `𝓞_K`-integrality `Proposition` (`torsion_mem_ringOfIntegers`), and the sound
  `ℤ[√D]` theorem for `D ∈ {-1, -2}` (`extendedNagellLutz_modFourNeOne`).
- [Refutations.lean](Papers/arxiv_2509_07524/Refutations.lean) — Order-`3` counterexample family, standing-hypothesis
  non-vacuity (including `addOrderOf P ≠ 2`), formal disproofs of `Claim`, `Theorem 3`, `Theorem 4`, and `Theorem 1`, plus a
  rational-integer `2`-torsion example illustrating the v2 `2`-torsion exclusion.
- [TorsionStructure.lean](Papers/arxiv_2509_07524/TorsionStructure.lean) — Refutation of the Subsection 3.1 `ℤ/3ℤ` and
  `ℤ/6ℤ` torsion claims over `ℚ(i)`, plus `twoTorsionSubgroup`, `solengCurve`, and the embedding of
  `E(F)[2]` into `ℤ/2ℤ × ℤ/2ℤ`.
- [ClassGroupHom.lean](Papers/arxiv_2509_07524/ClassGroupHom.lean) — Self-contained proof of `Theorem 2` / `Theorem 5`
  constructing an injective homomorphism from the `2`-torsion of `y² = x³ + (-2 m + b √(-d)) x`
  into a `ℤ/2ℤ × ℤ/2ℤ` subgroup of the class group of `ℚ(√(-p³ + 4 m p))` for infinitely many
  primes `p ∤ 2 m`.
