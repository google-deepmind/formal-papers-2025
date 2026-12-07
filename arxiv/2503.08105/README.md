# Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply connected bounded Domain

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ayantu Guteta Fite and Hunduma Legesse Geleta**, *"Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply connected bounded Domain"*, `arXiv:2503.08105` (`arXiv:2503.08105v1`, submitted 2025-03-11).

## Formalization Notes

Source: Ayantu Guteta Fite and Hunduma Legesse Geleta, *"Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply connected bounded Domain"*, `arXiv:2503.08105` (`arXiv:2503.08105v1`, `First_article_tex-Ayantu.tex`).

Below we document three statement discrepancies encountered while formalizing Section 3 of `arXiv:2503.08105v1`, together with the corresponding counterexamples on canonical complex-analysis carriers and the amended statements proved under standard Lean axioms.

---

### 1. Cross-Term Harmonicity, Complex-Scalar Partners, and Observations 1–3 (Section 3.1)

- **Source location**: `First_article_tex-Ayantu.tex`, Section 3.1, Theorem 3.2 and proof (lines 219–227), post-corollary summary (line 234), and Observations 1–3 (lines 236–240) in `arXiv:2503.08105v1`.
- **Note**:
  1. Theorem 3.2 states that for complex-valued harmonic functions $f = h + \overline{g}$ and $F = H + \overline{G}$ on a domain $\Omega \subset \mathbb{C}$, the product $fF$ is harmonic on $\Omega$ if and only if the cross-term $k(z) = h(z)\overline{G(z)} + H(z)\overline{g(z)}$ is constant on $\Omega$, and deduces at lines 225 and 234 that $F = \alpha h - \alpha\overline{g}$ for a nonzero real constant $\alpha$. While constancy of $k$ is sufficient for $fF$ to be harmonic, necessity does not hold: $fF = (hH + \overline{gG}) + k$ is harmonic on $\Omega$ if and only if $k$ is *harmonic* on $\Omega$ (equivalently, $h'(z)\overline{G'(z)} + H'(z)\overline{g'(z)} = 0$ on $\Omega$). In line 223 of the proof, harmonicity of $k$ ($k_{z\overline{z}} = 0$) does not force $k$ to be purely analytic or purely anti-analytic, nor does equality of a holomorphic ratio and an anti-holomorphic ratio force their common constant value $\alpha$ to be real rather than complex, nor must additive integration constants vanish.
  2. Consequently, on a bounded simply connected domain such as the open unit disk $\mathbb{D}$:
     - With $h(z) = z$, $g(z) = z$, $H(z) = z + 1$, and $G(z) = -z$, all four analytic components and $f, F, fF$ are non-constant harmonic functions on $\mathbb{D}$, yet $k(z) = \overline{z}$ is non-constant on $\mathbb{D}$.
     - With $h(z) = z$, $g(z) = z$, $H(z) = iz$, and $G(z) = iz$, $f(z) = z + \overline{z}$, $F(z) = i(z - \overline{z})$, and $(fF)(z) = i(z^2 - \overline{z}^2)$ are non-constant harmonic on $\mathbb{D}$ and $k \equiv 0$, yet $F$ is not of the form $\alpha h - \alpha\overline{g}$ for any $\alpha \in \mathbb{R}$, and the dilatations satisfy $\omega_f(z) = 1$ and $\omega_F(z) = 1 \neq -\omega_f(z)$ (affecting Observations 1 and 2 when $\alpha \in \mathbb{C} \setminus \mathbb{R}$).
     - When $f$ and $F$ are both holomorphic (which is permitted by Mortini's Theorem 2.2), $f(z) = z$ is univalent on $\mathbb{D}$ while $F(z) = z^2$ and $(fF)(z) = z^3$ are non-constant harmonic on $\mathbb{D}$, yet $F$ is not globally univalent on $\mathbb{D}$ (affecting Observation 3).
- **Lean counterexamples**:
  - `Papers.arxiv_2503_08105.counterexample_thm32_crossTerm_not_const` (`HarmonicProducts.lean`)
  - `Papers.arxiv_2503_08105.counterexample_thm32_not_real_scalar` (`HarmonicProducts.lean`)
  - `Papers.arxiv_2503_08105.counterexample_obs1_obs2_dilatation` (`HarmonicProducts.lean`)
  - `Papers.arxiv_2503_08105.counterexample_obs3_not_injOn` (`HarmonicProducts.lean`)
- **Sharp amended statements**:
  - `Papers.arxiv_2503_08105.harmonicOnNhd_mul_add_conj_of_harmonicCrossTerm_const` (sufficiency direction of Theorem 3.2 as stated)
  - `Papers.arxiv_2503_08105.harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm` ($fF$ is harmonic on $\Omega$ if and only if $k = h\overline{G} + H\overline{g}$ is harmonic on $\Omega$)
  - `Papers.arxiv_2503_08105.harmonicOnNhd_mul_add_conj_nonconst_iff` and `Papers.arxiv_2503_08105.mul_partner_eq_diff_sq_add` (when neither $h$ nor $g$ is constant on a connected open domain $\Omega$, $fF$ is harmonic on $\Omega$ if and only if $F = \alpha(h - \overline{g}) + \beta$ for some $\alpha, \beta \in \mathbb{C}$, yielding $fF = \alpha(h^2 - \overline{g}^2) + \beta f$)
  - `Papers.arxiv_2503_08105.norm_intrinsicDilatation_partner_eq`, `Papers.arxiv_2503_08105.not_harmonicOnNhd_mul_of_norm_intrinsicDilatation_ne`, `Papers.arxiv_2503_08105.complexJacobian_partner_eq_norm_sq_mul`, and `Papers.arxiv_2503_08105.exists_mem_nhds_injOn_partner` ($|\omega_F| = |\omega_f|$ and $J_F = |\alpha|^2 J_f$, giving local univalence of $F$ wherever $J_f \neq 0$ for any $\alpha \in \mathbb{C} \setminus \{0\}$).

---

### 2. Boundary Values of Harmonic Product Factors on the Unit Circle (Section 3.2)

- **Source location**: `First_article_tex-Ayantu.tex`, Section 1 summary equations (lines 134–147) and Section 3.2, Theorem 3.3, proof, Corollary 3.2, and Remark (lines 253–306) in `arXiv:2503.08105v1`.
- **Note**:
  Theorem 3.3 states that if $f, F,$ and $fF$ are complex-valued harmonic functions in the open unit disk $\mathbb{D}$ with boundary values $f(z) = \phi_1(z) + i\phi_2(z)$ on $\partial\mathbb{D}$, then $F(z) = \alpha\phi_2(z) + i\alpha\phi_1(z)$ on $\partial\mathbb{D}$ for some nonzero real constant $\alpha$; Corollary 3.2 deduces $(fF)(z) = i\alpha(\phi_1(z)^2 + \phi_2(z)^2)$ on $\partial\mathbb{D}$, and the Remark at line 305 further asserts $\phi_1(z)^2 + \phi_2(z)^2 = 1$ and $\alpha \in \{1, -1\}$ so that $fF$ is constant ($\pm i$) on $\partial\mathbb{D}$.

  In lines 267–268 of the proof, the Herglotz–Riesz integral $G_2(z) = \frac{1}{2\pi}\int_{-\pi}^{\pi}\frac{e^{it}+z}{e^{it}-z}\phi_2(e^{it})\,dt$ has *real part* (by Rudin's Theorem 11.9, cited as Theorem 2.3 at line 180) equal to the Poisson extension $v = \mathrm{Im}\,f$ of $\phi_2$, rather than imaginary part; similarly, at lines 276–285, $\mathrm{Im}\,G_1$ and $\mathrm{Im}\,G_2$ extend to the boundary harmonic conjugates $\tilde{\phi}_1$ and $\tilde{\phi}_2$ rather than $\phi_1$ and $\phi_2$. In addition, $z \in \partial\mathbb{D}$ means $|z|^2 = 1$, not $|f(z)|^2 = \phi_1(z)^2 + \phi_2(z)^2 = 1$.

  For the explicit non-constant harmonic pair $f(z) = z + \overline{z} = 2\,\mathrm{Re}\,z$ ($\phi_1(z) = 2\,\mathrm{Re}\,z$, $\phi_2(z) = 0$) and $F(z) = z - \overline{z} = 2i\,\mathrm{Im}\,z$ ($\alpha = 1$), both factors and $(fF)(z) = z^2 - \overline{z}^2 = 4i\,\mathrm{Re}(z)\,\mathrm{Im}(z)$ are continuous on $\overline{\mathbb{D}}$ and harmonic on $\mathbb{D}$, yet on $\partial\mathbb{D}$:
  - $F(1) = 0$ whereas $\alpha\phi_2(1) + i\alpha\phi_1(1) = 2i\alpha$, and $F(i) = 2i \neq 0$, so no nonzero $\alpha \in \mathbb{C}$ satisfies $F = \alpha\phi_2 + i\alpha\phi_1$ on $\partial\mathbb{D}$;
  - $(fF)(1) = 0$ while $(fF)((1 + i)/\sqrt{2}) = 2i$, so $fF$ neither equals $i\alpha(\phi_1^2 + \phi_2^2)$ for any $\alpha \neq 0$ nor is constant on $\partial\mathbb{D}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_08105.counterexample_thm33_cor32_remark` (`BoundaryValues.lean`)
  - `Papers.arxiv_2503_08105.counterexample_thm33_real_scalar` (`BoundaryValues.lean`)
  - `Papers.arxiv_2503_08105.counterexample_cor32_real_scalar` (`BoundaryValues.lean`)
- **Sharp amended statements**:
  When $f, F$ are continuous on $\overline{\mathbb{D}}$ and harmonic on $\mathbb{D}$ (`HarmonicContOnCl · (Metric.ball 0 1)`), $f$ is neither holomorphic nor anti-holomorphic on $\mathbb{D}$, $F$ is non-constant on $\mathbb{D}$, and $fF$ is harmonic on $\mathbb{D}$, the analytic and co-analytic components $h, g$ of $f = h + \overline{g}$ automatically extend continuously to $\overline{\mathbb{D}}$, producing disk-algebra functions $G_1, G_2 \in A(\mathbb{D})$ (`DiffContOnCl ℂ · (Metric.ball 0 1)`) equal on $\mathbb{D}$ to the Herglotz–Riesz integrals of $\phi_1 = \mathrm{Re}\,f$ and $\phi_2 = \mathrm{Im}\,f$ up to imaginary constants, with boundary harmonic conjugates $\tilde{\phi}_1 = \mathrm{Im}\,G_1$ and $\tilde{\phi}_2 = \mathrm{Im}\,G_2$ such that for some $\alpha \in \mathbb{C} \setminus \{0\}$ and $\beta \in \mathbb{C}$, on $\partial\mathbb{D}$:
  $$F(z) = \alpha\big(-\tilde{\phi}_2(z) + i\tilde{\phi}_1(z)\big) + \beta, \qquad (fF)(z) = \big(\phi_1(z) + i\phi_2(z)\big)\Big(\alpha\big(-\tilde{\phi}_2(z) + i\tilde{\phi}_1(z)\big) + \beta\Big).$$
  Proved in both intrinsic forward form (`Papers.arxiv_2503_08105.harmonicContOnCl_mul_exists_herglotz_boundary` and `Papers.arxiv_2503_08105.harmonicContOnCl_mul_boundary_of_diffContOnCl`, instantiated on $f(z) = z + \overline{z}, F(z) = z - \overline{z}$ in `Papers.arxiv_2503_08105.harmonicContOnCl_mul_boundary_benchmark_z_add_conj_z`) and constructive partner form (`Papers.arxiv_2503_08105.repaired_thm33_boundary_partner`, `Papers.arxiv_2503_08105.repaired_thm33_boundary_partner_sphere`, `Papers.arxiv_2503_08105.repaired_thm33_boundary_partner_real`, `Papers.arxiv_2503_08105.repaired_cor32_boundary_product`, and `Papers.arxiv_2503_08105.repaired_cor32_boundary_product_zero`).

---

### 3. Degree Dominance and Non-Holomorphicity Hypotheses for Harmonic Polynomial Products (Section 3.3)

- **Source location**: `First_article_tex-Ayantu.tex`, Section 3.3, Theorem 3.4 (lines 310–316; cf. preceding setup paragraph at lines 308–309) in `arXiv:2503.08105v1`.
- **Note**:
  While the paragraph preceding Theorem 3.4 (line 309) specifies $f = h + \overline{g}$ with analytic polynomials $h, g$ of degrees $n > m$ and partner $F = \alpha(h - \overline{g})$ ($\alpha \neq 0$), Theorem 3.4 itself omits both the non-holomorphic / non-constant hypothesis on $g$ and $F$ and Wilmshurst's strict inequality $n > m$:
  1. If $f(z) = z$ ($\deg f = n = 1$) and $F(z) = z^2$ ($\deg F = 2$), then $f$, $F$, and $(fF)(z) = z^3$ are all non-constant complex-valued harmonic polynomials, yet $fF$ has harmonic degree $3 \neq 2n = 2$ (and taking $F(z) = (z - 1)(z - 2)(z - 3)$ gives $4 > 2n^2 = 2$ zeros).
  2. If $f(z) = z + \overline{z}$ ($n = m = 1$) and $F(z) = z - \overline{z}$, then $f, F,$ and $(fF)(z) = z^2 - \overline{z}^2 = 4i\,\mathrm{Re}(z)\,\mathrm{Im}(z)$ are non-constant harmonic polynomials and $fF$ has harmonic degree $2n = 2$, yet $fF$ vanishes on the entire union $\mathbb{R} \cup i\mathbb{R}$ of the coordinate axes and therefore has infinitely many zeros in $\mathbb{C}$ rather than at most $2n^2 = 2$.
- **Lean counterexamples**:
  - `Papers.arxiv_2503_08105.counterexample_thm34_holomorphic_degree` (`ProductZeros.lean`)
  - `Papers.arxiv_2503_08105.counterexample_thm34_holomorphic_zeros` (`ProductZeros.lean`)
  - `Papers.arxiv_2503_08105.counterexample_thm34_equal_degree_infinite_zeros` (`ProductZeros.lean`)
- **Sharp amended statements**:
  When $f = h + \overline{g}$ has $\deg h = n > \deg g > 0$ (or symmetrically $\deg g = n > \deg h > 0$), $F = H + \overline{G}$ is non-constant, and $fF$ is harmonic on $\mathbb{C}$, the harmonic product classification implies $F = \alpha(h - \overline{g}) + \beta$ for some $\alpha \in \mathbb{C} \setminus \{0\}$ and $\beta \in \mathbb{C}$, so $fF$ is a complex-valued harmonic polynomial of exact harmonic degree $2n$ whose zero set in $\mathbb{C}$ is finite of cardinality at most $2n^2$, with pointwise vanishing-order additivity $\mathrm{ord}_{z_0}(fF) = \mathrm{ord}_{z_0}(f) + \mathrm{ord}_{z_0}(F)$ and total product multiplicity sum at most $2n^2$. Proved in `Papers.arxiv_2503_08105.harmonicPoly_mul_degree_and_ncard_zeros_le`, `Papers.arxiv_2503_08105.harmonicPolyDegree_eq_two_mul_of_evalHarmonicPoly_eq_mul`, `Papers.arxiv_2503_08105.harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le`, `Papers.arxiv_2503_08105.harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le_right`, `Papers.arxiv_2503_08105.harmonicPoly_mul_degree_and_ncard_zeros_le_right`, `Papers.arxiv_2503_08105.partner_harmonicPoly_degree_and_ncard_zeros_le`, and `Papers.arxiv_2503_08105.partner_product_sum_zeroOrder_le`, with exact attainment $2n^2 = 8$ at $n = 2$ established in `Papers.arxiv_2503_08105.thm34_sharp_deg_two_eight_zeros`.

## Source & Attribution

- **Title**: *Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply connected bounded Domain*
- **Author(s)**: Ayantu Guteta Fite, Hunduma Legesse Geleta
- **Copyright**: Copyright © 2025 Ayantu Guteta Fite, Hunduma Legesse Geleta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08105 (`arXiv:2503.08105`, version `arXiv:2503.08105v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules under `Papers/arxiv-2503.08105/` and the umbrella `Papers/arxiv-2503.08105.lean` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external or custom axioms:

- Every preliminary result in Section 2 — including the real harmonic product theorem of Hayman, Amdeberhan, and Bivens (1999), Mortini's complex harmonic product classification (2002), Rudin's Poisson and Herglotz–Riesz integral representation on the unit disk, the continuous complex Dirichlet problem on the unit disk, and Wilmshurst's $n^2$ root and multiplicity bound for complex-valued harmonic polynomials (1994/1998) — is proved from first principles under standard Lean axioms.
- Every result in Section 3 is formalized on canonical complex-analysis and polynomial carriers (`ℂ → ℂ`, `InnerProductSpace.HarmonicOnNhd`, `InnerProductSpace.HarmonicContOnCl`, `AnalyticOnNhd`, `Complex.planarWirtingerDeriv`, `Complex.planarWirtingerDerivBar`, `Complex.complexJacobian`, `poissonKernel`, `herglotzRieszKernel`, `TauCeti.planarPoissonIntegral`, and `Polynomial ℂ`).
- Statement discrepancies in Section 3 of `arXiv:2503.08105v1` (affecting the necessity direction of Theorem 3.2 and Observations 1–3, the Herglotz real/imaginary identification in Theorem 3.3, Corollary 3.2, and the Section 3.2 Remark, and the omitted degree-dominance and non-holomorphicity hypotheses in Theorem 3.4) are documented in `## Formalization Notes` alongside self-contained counterexamples on the open unit disk and complex plane and sharp amended theorems.

## Module Structure

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2503.08105/Defs.lean` | Section 2 (Definitions 2.1–2.2) & Wirtinger product calculus | Real, complex, and normalized $\mathbb{C}$-harmonic conjugates (`IsRealHarmonicConjugateOn`, `IsComplexHarmonicConjugateOn`, `IsNormalizedComplexHarmonicConjugateOn`, `normalizedHarmonicConjugateDecomp`); sense-preserving/reversing predicates, analytic and intrinsic dilatations (`secondDilatation`, `intrinsicDilatation`), and conformality (`conformalAt_add_conj_of_isSensePreservingAt_iff`); cross-term `harmonicCrossTerm`; harmonic polynomial evaluation and decomposition-invariant degree (`evalHarmonicPoly`, `harmonicPolyDegree`, `harmonicPolyDegree_eq_of_evalHarmonicPoly_eq`); Wirtinger product harmonicity (`harmonicOnNhd_mul_iff_wirtinger`). |
| `Papers/arxiv-2503.08105/HarmonicProducts.lean` | Section 2 (Theorems 2.1–2.2) & Section 3.1 (Theorems 3.1–3.2, Corollary 3.1, Observations 1–5) | Hayman–Amdeberhan–Bivens real harmonic product theorem (`exists_realHarmonicConjugate_of_harmonicOnNhd_mul`); Mortini's complex harmonic product classification and converse (`mortini_harmonicOnNhd_mul_classification`, `harmonicOnNhd_and_mul_of_isNormalizedComplexHarmonicConjugateOn`); harmonic square theorem (`harmonicOnNhd_sq_add_conj_iff`, `harmonicOnNhd_sq_real_iff`); cross-term harmonicity equivalence and complex-scalar partner decomposition $F = \alpha(h - \overline{g}) + \beta$ (`harmonicOnNhd_mul_add_conj_iff_harmonicCrossTerm`, `harmonicOnNhd_mul_add_conj_nonconst_iff`); real-scalar dilatation negation (`secondDilatation_real_partner_eq_neg`); Observations 1–5 (`norm_intrinsicDilatation_partner_eq`, `exists_mem_nhds_injOn_partner`, `obs4_quotient_not_harmonic`, `obs5_opposite_dilatation_mul_harmonic_iff`) and counterexamples. |
| `Papers/arxiv-2503.08105/BoundaryValues.lean` | Section 2 (Theorem 2.3 & Dirichlet problem) & Section 3.2 (Theorem 3.3, Corollary 3.2, Remark) | Unit-disk Herglotz–Riesz integral on $[-\pi, \pi]$ and Rudin's Theorem 11.9 (`unitDiskHerglotzIntegral_eq_intervalIntegral_neg_pi_pi`, `rudin_poisson_and_herglotz_unitDisk`); complex Dirichlet problem on $\mathbb{D}$ (`harmonicContOnCl_unitDiskDirichletExtension`); counterexamples to the literal boundary formulas (`counterexample_thm33_cor32_remark`); intrinsic forward and constructive Herglotz–Poisson harmonic-conjugate boundary formulas for $F$ and $fF$ (`harmonicContOnCl_mul_exists_herglotz_boundary`, `harmonicContOnCl_mul_boundary_of_diffContOnCl`, `repaired_thm33_boundary_partner_sphere`, `repaired_cor32_boundary_product`, `harmonicContOnCl_mul_boundary_benchmark_z_add_conj_z`). |
| `Papers/arxiv-2503.08105/Wilmshurst.lean` | Section 2 (Theorem 2.4 & Bshouty–Hengartner–Suez sharpness) | Complete proof of Wilmshurst's $n^2$ zero bound (`wilmshurst_ncard_zeros_le`, `wilmshurst_ncard_zeros_le_of_degree_eq`) and symmetric/decomposition-invariant multiplicity-counted bounds (`wilmshurst_sum_zeroOrder_le`, `wilmshurst_sum_zeroOrder_le_of_lt_degree_right`, `harmonicPolyZeroOrder_swap`, `harmonicPolyZeroOrder_eq_of_evalHarmonicPoly_eq`) via the $(m + n) \times (m + n)$ Sylvester resultant matrix; equal-degree infinite-zero family (`exists_equal_degree_harmonicPoly_infinite_zeros`); degree-$2$ sharpness example attaining $n^2 = 4$ zeros (`wilmshurst_sharp_deg_two`). |
| `Papers/arxiv-2503.08105/ProductZeros.lean` | Section 3.3 (Theorem 3.4) | Intrinsic harmonic polynomial product classification, exact harmonic degree $2n$, pointwise zero-order additivity, and $2n^2$ zero-count and product-multiplicity bounds (`harmonicPoly_mul_degree_and_ncard_zeros_le`, `harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le`, `harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le_right`, `partner_harmonicPoly_degree_and_ncard_zeros_le`, `partner_product_sum_zeroOrder_le`); counterexamples when holomorphicity or $n = m$ is allowed (`counterexample_thm34_holomorphic_degree`, `counterexample_thm34_equal_degree_infinite_zeros`); explicit degree-$2$ example $(z^2 + \overline{z})(z^2 - \overline{z} - \frac{11}{100})$ attaining $2n^2 = 8$ distinct zeros (`thm34_sharp_deg_two_eight_zeros`). |
| `Papers/arxiv-2503.08105.lean` | Full paper umbrella | Re-exports all modules under `namespace Papers.arxiv_2503_08105`. |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_08105'
lake exe axioms --module 'Papers.arxiv_2503_08105'
```
