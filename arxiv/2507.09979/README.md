# Global $GL_2$ Hecke-Baxter operator (`arXiv:2507.09979v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anton A. Gerasimov, Dmitry R. Lebedev, and Sergey V. Oblezin,
*Global $GL_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`, compiled source
`HBGL2Qv2.tex`).

## Formalization Notes

This document records statement discrepancies identified while formalizing Anton A. Gerasimov,
Dmitry R. Lebedev, and Sergey V. Oblezin, *Global $GL_2$ Hecke-Baxter operator*
(`arXiv:2507.09979v2`, `HBGL2Qv2.tex`). Every item below is
accompanied by a compiling Lean 4 counterexample on the paper's actual mathematical objects and a
proved amended statement in `Papers.arxiv_2507_09979.HeckeBaxter`.

### 1. Determinant of the Cusp Coset Representative in Lemma 3.2

- **Source location**: `HBGL2Qv2.tex`, Section 3, Lemma 3.2 (lines 1287–1293,
  eqs. `(3.27)`–`(3.28)`).
- **Source statement**: States $\det \gamma_{(m,n)} = kn - lm = 1$ for all coset representatives
  $\gamma_{(m,n)}$ of $\mathrm{GL}_2(\mathbb{Z})/B(\mathbb{Z})$, while choosing $k = 0, l = 1$ at
  $(m, n) = (1, 0)$.
- **Note**: For $(m, n) = (1, 0)$ and $(k, l) = (0, 1)$, the matrix
  $\gamma_{(1,0)} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ has
  $\det \gamma_{(1,0)} = -1 \ne 1$. Thus the coset decomposition holds in
  $\mathrm{GL}_2(\mathbb{Z})/B(\mathbb{Z})$ with $|\det \gamma_{(m,n)}| = 1$ (matching line 1314
  of the proof), rather than with $\det \gamma_{(m,n)} = 1$.
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2Cosets.lean`):
  `HeckeBaxter.swapGL2Z_det_neg_one` proves $\det \gamma_{(1,0)} = -1$, while
  `HeckeBaxter.borelCosetRep`, `HeckeBaxter.existsUnique_borelCosetRep`, and
  `HeckeBaxter.gl2ZBorelQuotEquiv` prove the exact right-coset decomposition of
  $\mathrm{GL}_2(\mathbb{Z})/B(\mathbb{Z})$.

### 2. Formal Division by $n$ at $(n, m) = (0, 1)$ in the Proof of Proposition 3.1

- **Source location**: `HBGL2Qv2.tex`, Section 3, proof of Proposition 3.1 (lines 1397–1406).
- **Source statement**: Evaluates $\int_{\mathbb{R}} dx\,\delta(m + xn)\,f(x)$ at $x = -m/n$ with
  prefactor $|n|^{\imath(\gamma_1 - \gamma_2) - 1}$ for every $(n, m) \in \mathcal{P}$, including
  the cusp pair $(n, m) = (0, 1)$.
- **Note**: At $n = 0$, $m/n$ and $|n|^{\imath(\gamma_1 - \gamma_2) - 1}$ are undefined by
  direct substitution.
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2Eisenstein.lean`):
  `HeckeBaxter.tendsto_cusp_principalSeriesAction_sphericalVector` proves that as $x \to +\infty$,
  $|x|^{1 - \imath(\gamma_1 - \gamma_2)} (\pi_\gamma(g)\phi_{O_2})(x) \to
  (c^2 + d^2)^{(\imath(\gamma_1 - \gamma_2) - 1)/2}$, rigorously recovering the $(n, m) = (0, 1)$
  term in `HeckeBaxter.gl2Eisenstein_eq_tsum_sphericalInduced`.

### 3. Missing Absolute Value on $\mathrm{Im}(\alpha \cdot \tau)$ in Proposition 3.2

- **Source location**: `HBGL2Qv2.tex`, Section 3, Proposition 3.2 (line 1451,
  eq. `(3.44)`).
- **Source statement**: Writes
  $\Phi_\gamma(\tau, t) = t^{\imath(\gamma_1 + \gamma_2)/2}
  \sum_{\alpha \in \mathrm{GL}_2(\mathbb{Z})/B(\mathbb{Z})}
  (\mathrm{Im}(\alpha \cdot \tau))^{(\imath(\gamma_2 - \gamma_1) + 1)/2}$
  with $\alpha \cdot \tau = (k + \tau l)/(m + \tau n)$.
- **Note**: Because $\mathrm{Im}(\alpha \cdot \tau) = (\det \alpha)\,\mathrm{Im}(\tau)/|m + \tau n|^2$
  (eq. `(3.46)`), any representative $\alpha \in \mathrm{GL}_2(\mathbb{Z})$ with $\det \alpha = -1$
  (such as $\bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ or
  $\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & -1 \end{smallmatrix}\bigr)$) gives
  $\mathrm{Im}(\alpha \cdot \tau) < 0$ for $\tau \in \mathcal{H}_+$, introducing an extraneous
  branch-cut factor $(-1)^w$ in $(\mathrm{Im}(\alpha \cdot \tau))^w$.
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2Eisenstein.lean`):
  `HeckeBaxter.literal_prop32_swap_cusp_ne` exhibits an explicit counterexample at $\tau = \imath$
  and the in-domain parameter $\gamma = (3\imath, \imath)$ ($\mathrm{Im}(\gamma_1) = 3 \ne 0$,
  $\mathrm{Im}(\gamma_2) = 1 \ne 0$) for the cusp representative
  $\bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$.
  `HeckeBaxter.gl2Eisenstein_upperHalfPlaneRep_eq_im` proves the general identity using
  $|\mathrm{Im}(\alpha \cdot \tau)|$, and
  `HeckeBaxter.gl2Eisenstein_upperHalfPlaneRep_eq_im_of_det_one` proves the literal formula when
  coset representatives are chosen with $\det \alpha = 1$.

### 4. Strict Positivity $b_i > 0$ on Upper-Triangular Coset Representatives in Lemma 4.1

- **Source location**: `HBGL2Qv2.tex`, Section 4, Lemma 4.1 (line 1550, eq. `(4.5)`).
- **Source statement**: Specifies $\alpha_i = \bigl(\begin{smallmatrix} a_i & b_i \\ 0 & d_i \end{smallmatrix}\bigr)$
  with $a_i, b_i, d_i > 0$, $a_i d_i = n$, and $0 \le b_i < d_i$.
- **Note**: The condition $b_i > 0$ is incompatible with $0 \le b_i < d_i$ whenever $d_i = 1$
  (for example at $n = 1$, where $\mathrm{Mat}_2^{(1)}(\mathbb{Z}) = \mathrm{GL}_2(\mathbb{Z})$ has
  $\sigma(1) = 1$ coset represented by $I_2$ with $b_1 = 0$, and in Lemma 4.2 line 1700 where the
  proof sums over $0 \le b < d$).
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2Cosets.lean`):
  `HeckeBaxter.not_exists_upperTriRep_pos_b_one` proves that no representative at $n = 1$ has
  $b > 0$; `HeckeBaxter.UpperTriRepIndex`, `HeckeBaxter.card_upperTriRepIndex`, and
  `HeckeBaxter.existsUnique_gl2Z_mul_upperTriRep` use $0 \le b < d$.

### 5. Left vs. Right Convolution in the Archimedean $GL_2(\mathbb{R})$ Hecke-Baxter Operator

- **Source location**: `HBGL2Qv2.tex`, Section 4, eqs. `(4.35)`–`(4.37)` (lines 1889–1905).
- **Source statement**: Defines $(Q_s^{GL_2(\mathbb{R})} \cdot f)(\tilde{g}) =
  \int_{GL_2(\mathbb{R})} d\mu^G(g)\,|\det g|^{s + 1/2}\,f(g^{-1}\tilde{g})$ and states
  $(Q_s^{GL_2(\mathbb{R})} \cdot \Phi_\gamma)(g) = L^{GL_2(\mathbb{R})}(s \mid \gamma)\,\Phi_\gamma(g)$.
- **Note**: Because $\Phi_\gamma$ is left $\mathrm{GL}_2(\mathbb{Z})$-invariant and right
  $O_2$-invariant (rather than left $O_2$-invariant), the $O_2$-biinvariant Gaussian kernel
  requires right convolution $f(\tilde{g} g^{-1})$ (as used in line 1990 of the proof of Theorem 4.1,
  which integrates $\Phi_\gamma(\alpha \tilde{g} g^{-1})$). Under literal left convolution
  $f(g^{-1}\tilde{g})$, the $O_2$-integral averages $\Phi_\gamma$ over left $O_2$-translates and
  does not reproduce $L^{GL_2(\mathbb{R})}(s \mid \gamma)\,\Phi_\gamma(\tilde{g})$.
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2Archimedean.lean`):
  `HeckeBaxter.gl2ArchOpLeft_gl2Eisenstein_ne` proves at $s = 2$, the in-domain parameter
  $\gamma = (3\imath, \imath)$ ($\mathrm{Im}(\gamma_1) = 3 \ne 0$, $\mathrm{Im}(\gamma_2) = 1 \ne 0$),
  and $\tilde{g} = \mathrm{diag}(10000, 1)$ that
  $(Q_{\mathrm{left}, 2}^{GL_2(\mathbb{R})} \Phi_\gamma)(\tilde{g}) \ne
  L^{GL_2(\mathbb{R})}(2 \mid \gamma)\,\Phi_\gamma(\tilde{g})$. `HeckeBaxter.gl2ArchOp` and
  `HeckeBaxter.gl2ArchOp_gl2Eisenstein` establish eq. `(4.37)` for right convolution.

### 6. Determinant Exponent in the $2 \times 2$ Matrix Theta Inversion Formula

- **Source location**: `HBGL2Qv2.tex`, Section 4, eq. `(4.50)` (line 2019) and
  Section 5, eq. `(5.28)` (line 2288).
- **Source statement**: Writes $\Theta(0 \mid T) = (\det(-\imath T))^{1/2}\,\Theta(0 \mid -T^{-1})$
  and $\Theta(0 \mid -T^{-1}) = (\det T)^{1/2}\,\Theta(0 \mid T)$ for
  $\Theta(0 \mid T) = \sum_{\alpha \in \mathrm{Mat}_2(\mathbb{Z})} \exp(\imath\pi\mathrm{Tr}(T \alpha \alpha^\top))$.
- **Note**: Since $\mathrm{Mat}_2(\mathbb{Z}) \cong \mathbb{Z}^2 \oplus \mathbb{Z}^2$ is a
  rank-$4$ lattice (two independent columns in $\mathbb{Z}^2$), for $T = \imath A$ ($A > 0$) we
  have $\Theta(0 \mid \imath A) = \theta_{\mathbb{Z}^2}(A)^2$. Poisson summation on $\mathbb{Z}^2$
  gives $\theta_{\mathbb{Z}^2}(A^{-1}) = (\det A)^{1/2}\,\theta_{\mathbb{Z}^2}(A)$, so squaring
  yields determinant exponent $1$ rather than $1/2$:
  $\Theta(0 \mid \imath A^{-1}) = (\det A)\,\Theta(0 \mid \imath A)$ (equivalently
  $\Theta(0 \mid T) = \det(-\imath T)\,\Theta(0 \mid -T^{-1})$ on the Siegel upper half-space).
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2Theta.lean`):
  `HeckeBaxter.gl2Theta_four_smul_one_ne_sqrt_det` proves at $A = 4 I_2$ ($\det A = 16$,
  $\sqrt{\det A} = 4$) that $\Theta(0 \mid \imath A^{-1}) = 16\,\Theta(0 \mid \imath A) \ne
  \sqrt{\det A}\,\Theta(0 \mid \imath A)$; `HeckeBaxter.gl2Theta_nonsing_inv` and
  `HeckeBaxter.gl2Theta_inv_gram` prove the corrected positive-definite inversion law, and
  `HeckeBaxter.neg_inv_symmetric_and_im_posDef`, `HeckeBaxter.gl2ThetaC_inv`, and
  `HeckeBaxter.gl2ThetaC_nonsing_inv` establish the general complex-symmetric Siegel upper
  half-space duality law.

### 7. Unshifted Determinant Exponent and Functional Symmetry in Eqs. `(4.51)`, `(5.1)`, `(5.2)`, `(5.23)`, and Proposition 5.1

- **Source location**: `HBGL2Qv2.tex`, Section 4, eq. `(4.51)` (lines 2024–2029)
  and Section 5, eqs. `(5.1)`–`(5.2)` and Proposition 5.1 (eq. `(5.23)`, lines 2086, 2091–2094,
  2248–2255).
- **Source statement**: Evaluates the unshifted quotient integral
  $I(s) = \int_{GL_2(\mathbb{R})/GL_2(\mathbb{Z})} d\mu(g)\,|\det g|^s\,\Theta^*(0 \mid \imath g^\top g)$
  as $\xi^{GL_2}(s \mid 0) = \pi^{-s}\Gamma(s/2)^2\zeta(s)^2$ with functional equation
  $s \mapsto 1 - s$.
- **Note**: Unfolding $\Theta^*(0 \mid \imath g^\top g)$ over $GL_2(\mathbb{Z})$ gives the
  Godement–Jacquet Gaussian integral
  $\int_{GL_2(\mathbb{R})} d\mu(g)\,|\det g|^s\,e^{-\pi\mathrm{Tr}(g^\top g)} =
  \Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(s - 1)$ (rather than $\Gamma_{\mathbb{R}}(s)^2$), and
  summing $|\det \alpha|^{-s}$ over $\alpha \in GL_2(\mathbb{Z})\backslash \mathrm{Mat}_2^*(\mathbb{Z})$
  gives $\zeta(s)\,\zeta(s - 1)$ (rather than $\zeta(s)^2$). Consequently, $I(s)$ converges for
  $\mathrm{Re}(s) > 2$ and equals $\Lambda(s)\,\Lambda(s - 1) =
  \xi^{GL_2}(s - 1/2 \mid (-\imath/2, \imath/2))$, which satisfies $s \mapsto 2 - s$ symmetry
  rather than $s \mapsto 1 - s$ symmetry (whereas $\xi^{GL_2}(s \mid 0) = \Lambda(s)^2$ has
  $s \mapsto 1 - s$ symmetry and equals $I(s + 1/2)$).
- **Lean witnesses and repair** (`Papers/arxiv-2507.09979/GL2Archimedean.lean`,
  `Papers/arxiv-2507.09979/GL2ZetaIntegral.lean`):
  `HeckeBaxter.integral_gl2Haar_det_cpow_exp_neg_trace` evaluates the Gaussian integral as
  $\Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(s - 1)$;
  `HeckeBaxter.gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul`,
  `HeckeBaxter.gl2ZetaQuotientIntegral_add_half`, and
  `HeckeBaxter.unshiftedGL2CompletedZeta_two_sub` establish $I(w) = \Lambda(w)\Lambda(w - 1)$,
  $I(s + 1/2) = \xi^{GL_2}(s \mid (-\imath/2, \imath/2))$, and $w \mapsto 2 - w$ symmetry; and
  `HeckeBaxter.gl2ZetaQuotientIntegral_three_ne_gl2CompletedZeta_zero` and
  `HeckeBaxter.unshiftedGL2CompletedZeta_one_sub_three_ne` provide explicit counterexamples at
  $w = 3$.

### 8. Congruence Semigroup Inclusion $\Gamma(N) = I_2 + N\,\mathrm{Mat}_2(\mathbb{Z}) \subset GL_2(\mathbb{Z})$ in Eq. `(4.54)`

- **Source location**: `HBGL2Qv2.tex`, Section 4, eq. `(4.54)` (line 2074).
- **Source statement**: Writes $\Gamma(N) = \mathrm{Id} + N\,\mathrm{Mat}_2(\mathbb{Z}) \subset GL_2(\mathbb{Z})$.
- **Note**: For any $N \ge 1$, the matrix $(1 + N) I_2 = I_2 + N I_2$ belongs to
  $I_2 + N\,\mathrm{Mat}_2(\mathbb{Z})$ and has determinant $(1 + N)^2 \ge 4 \ne \pm 1$, so it is
  not invertible in $\mathrm{Mat}_2(\mathbb{Z})$. Rather, $I_2 + N\,\mathrm{Mat}_2(\mathbb{Z})$ is
  a multiplicative semigroup of integer matrices (with $\det \equiv 1 \pmod N$, hence nonsingular
  for $N \ge 2$).
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL2GlobalOp.lean`):
  `HeckeBaxter.not_congruenceMatSemigroup_subset_isUnit` proves that
  $\mathrm{congruenceMatSemigroup}(N) \not\subseteq \mathrm{IsUnit}$ for every $N \ge 1$, while
  `HeckeBaxter.mul_mem_congruenceMatSemigroup`,
  `HeckeBaxter.det_ne_zero_of_mem_congruenceMatSemigroup`, and
  `HeckeBaxter.tendsto_gl2CongruenceKernel_atTop` establish the multiplicative semigroup structure
  and the $N \to +\infty$ Archimedean limit.

### 9. Omitted Singular Orbits and Stabilizer $\mathrm{St}_I$ in Appendix Lemma 5.1

- **Source location**: `HBGL2Qv2.tex`, Section 5 (Appendix), Lemma 5.1 (lines 2108–2132,
  eqs. `(5.4)`–`(5.7)`).
- **Source statement**: Decomposes $\mathrm{Mat}_2^{(0)}(\mathbb{Z}) =
  \{\gamma \in \mathrm{Mat}_2(\mathbb{Z}) \mid \det \gamma = 0\}$ into left $GL_2(\mathbb{Z})$-orbits
  of $\beta_I = \bigl(\begin{smallmatrix} a & b \\ 0 & 0 \end{smallmatrix}\bigr)$ ($a \in \mathbb{Z}_+, b \in \mathbb{Z}$)
  and $\beta_{II} = \bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$, and states
  $\mathrm{St}_I = \bigl\{\bigl(\begin{smallmatrix} \pm 1 & m \\ 0 & 1 \end{smallmatrix}\bigr) \mid m \in \mathbb{Z}\bigr\}$.
- **Discrepancies**:
  1. In the $a = 0$ case of the proof (lines 2155–2195), dividing by $\gcd(b, d)$ requires
     $(b, d) \ne (0, 0)$ and produces $\bigl(\begin{smallmatrix} 0 & 0 \\ 0 & \gcd(b, d) \end{smallmatrix}\bigr)$
     rather than $\beta_{II} = \bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$.
     Consequently, both the zero matrix $\bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$
     and all rank-$1$ matrices with first column zero and $\gcd(b, d) > 1$ (such as
     $\bigl(\begin{smallmatrix} 0 & 0 \\ 0 & 2 \end{smallmatrix}\bigr)$) lie outside
     $\bigsqcup \mathrm{GL}_2(\mathbb{Z})\,\beta_I \cup \mathrm{GL}_2(\mathbb{Z})\,\beta_{II}$.
  2. In eq. `(5.7)` (line 2127), the diagonal signs in $\mathrm{St}_I$ are printed as
     $\bigl(\begin{smallmatrix} \pm 1 & m \\ 0 & 1 \end{smallmatrix}\bigr)$, whereas lines
     2235–2239 of the proof derive $\lambda_1 = 1, \lambda_3 = 0, |\lambda_4| = 1$, i.e.
     $\bigl(\begin{smallmatrix} 1 & m \\ 0 & \pm 1 \end{smallmatrix}\bigr)$ (since
     $\bigl(\begin{smallmatrix} -1 & m \\ 0 & 1 \end{smallmatrix}\bigr) \beta_I = -\beta_I \ne \beta_I$
     for $a > 0$).
- **Lean witnesses and repair** (`Papers/arxiv-2507.09979/GL2BorelCosets.lean`):
  `HeckeBaxter.zero_not_in_literal_lemma51_orbits`,
  `HeckeBaxter.diag_zero_two_not_in_literal_lemma51_orbits`, and
  `HeckeBaxter.neg_one_not_in_stabilizer_betaI` prove these three counterexamples;
  `HeckeBaxter.SingularOrbitRep`, `HeckeBaxter.existsUnique_singularOrbitRep`,
  `HeckeBaxter.stabilizer_betaI_iff`, and `HeckeBaxter.stabilizer_betaII_iff` establish the
  complete disjoint orbit decomposition of $\mathrm{Mat}_2^{(0)}(\mathbb{Z})$ (including $0$ and
  $\bigl(\begin{smallmatrix} 0 & 0 \\ 0 & d \end{smallmatrix}\bigr)$ for $d \in \mathbb{Z}_+$) and
  the exact stabilizers.

### 10. Radial $a_2$-Integration Limits and Unfolded Cusp Divergence in Appendix Proposition 5.1

- **Source location**: `HBGL2Qv2.tex`, Section 5 (Appendix), proof of Proposition 5.1
  (lines 2411–2510, eqs. `(5.45)`, `(5.51)`, `(5.55)`, `(5.56)`).
- **Source statement**: Evaluates the singular-orbit Iwasawa integrals $Z_{II}^{\le 1}(s)$,
  $Z_{II}^{\ge 1}(\tilde{s})$ with outer $a_2$-limits $\int_0^1 da_2\,a_2\,e^{-\pi a_2^2}$, and
  evaluates $Z_I^{\le 1}(s)$, $Z_I^{\ge 1}(\tilde{s})$ by unfolding $\Xi$ term-by-term to
  $\frac{1}{s-1} \int_0^1 da_1\,a_1 \sum_{a \in \mathbb{Z}_+, b \in \mathbb{Z}} e^{-\pi(a^2+b^2)a_1^2}$.
- **Discrepancies**:
  1. For $a_1, a_2 > 0$ with $a_1 a_2 \le 1$ (resp. $a_1 a_2 \ge 1$), the inner range
     $0 < a_1 \le a_2^{-1}$ (resp. $a_2^{-1} \le a_1 < \infty$) applies for all $a_2 \in (0, \infty)$,
     not $a_2 \in (0, 1)$. Truncating $a_2$ to $(0, 1)$ multiplies the value by $1 - e^{-\pi}$,
     whereas integrating over $a_2 \in (0, \infty)$ gives $\frac{1}{2\pi(s - 1)}$ (resp.
     $\frac{1}{2\pi(1 - \tilde{s})}$).
  2. Unfolding $\Xi$ term-by-term over $\mathcal{H}_{\le}$ produces divergent cusp integrals: in
     particular, the printed outer integral
     $\int_0^1 a_1 \sum_{a \in \mathbb{Z}_+, b \in \mathbb{Z}} e^{-\pi(a^2+b^2)a_1^2}\,da_1$
     diverges to $+\infty$ because the $b$-sum grows like $a_1^{-1}$ as $a_1 \to 0^+$.
- **Lean witnesses and repair** (`Papers/arxiv-2507.09979/GL2ZetaIntegral.lean`):
  `HeckeBaxter.orbitII_iwasawa_le_one`, `HeckeBaxter.orbitII_iwasawa_ge_one`, and
  `HeckeBaxter.orbitII_truncated_Ioo_ne_full` prove the exact $(0, \infty)$ evaluations and prove
  inequality against the $(0, 1)$-truncated integral; `HeckeBaxter.lintegral_orbitI_z10_eq_top`
  proves that the Lebesgue integral in eq. `(5.51)` equals $\top$ ($+\infty$); and
  `HeckeBaxter.gl2ZetaQuotientIntegral_eq_split_quotientGeOne` and
  `HeckeBaxter.gl2CompletedZeta_trivialRep_eq_split_quotientGeOne` prove the convergent
  Riemann--Godement--Jacquet split of the quotient zeta integral over $\mathcal{H}_{\ge}$.

### 11. Prefactor $1/2$ in the $N \to \infty$ Limit of the $GL_1$ Congruence Kernel

- **Source location**: `HBGL2Qv2.tex`, Section 2, eq. `(2.38)` (line 948) and lines 963–965,
  comparing with eq. `(2.18)` (line 696).
- **Source statement**: Defines $\widehat{Q}_{s,N}^{GL_1}(x) =
  \frac{1}{2}\,|x|^s\,\Theta^{(N)}(0 \mid \imath x^2)$ ($N > 1$) and states that as $N \to +\infty$
  this modified global kernel turns into the Archimedean kernel $Q_s^{GL_1(\mathbb{R})}(x) =
  |x|^s e^{-\pi x^2}$.
- **Note**: Because $\Theta^{(N)}(0 \mid \imath x^2) \to e^{-\pi x^2}$ as $N \to \infty$,
  the factor $\frac{1}{2}$ in $\widehat{Q}_{s,N}^{GL_1}(x)$ persists in the limit:
  $\lim_{N \to \infty} \widehat{Q}_{s,N}^{GL_1}(x) = \frac{1}{2} Q_s^{GL_1(\mathbb{R})}(x) \ne
  Q_s^{GL_1(\mathbb{R})}(x)$ for every $x \ne 0$ (matching the $\frac{1}{2}$ normalization of
  $Q_s^{GL_1(\mathbb{R})}$ on $\mathbb{R}_+$ vs. $\mathbb{R}^*$).
- **Lean witness and repair** (`Papers/arxiv-2507.09979/GL1HeckeBaxter.lean`):
  `HeckeBaxter.gl1CongruenceKernel_limit_ne_gl1ArchKernel` and
  `HeckeBaxter.gl1CongruenceKernel_limit_zero_one_ne` prove $\frac{1}{2} Q_s^{GL_1(\mathbb{R})}(x)
  \ne Q_s^{GL_1(\mathbb{R})}(x)$ for all $x \ne 0$ (and explicitly at $s = 0, x = 1$), while
  `HeckeBaxter.tendsto_gl1CongruenceKernel_atTop` proves the exact convergence to
  $\frac{1}{2} Q_s^{GL_1(\mathbb{R})}(x)$.

### 12. Convergence Condition $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$ and Boundary Resonance in Lemma 3.1

- **Source location**: `HBGL2Qv2.tex`, Section 3, Lemma 3.1 (eq. `(3.17)`, lines 1119–1142,
  with standing hypotheses at lines 1103–1105).
- **Source statement**: States without a convergence inequality on $\gamma = (\gamma_1, \gamma_2)$
  that $\phi^\vee_{\mathrm{GL}_2(\mathbb{Z})}(x) =
  \sum_{(m,n)\in \mathcal{P}} |n|^{-\imath(\bar{\gamma}_1 - \bar{\gamma}_2)} \delta(m + nx)$
  defines the unique (up to scalar) $\mathrm{GL}_2(\mathbb{Z})$-invariant generalized vector in
  $\mathcal{V}_{\bar\gamma}^{(g)}$ (requiring only $\mathrm{Im}(\gamma_1), \mathrm{Im}(\gamma_2) \ne 0$
  at line 1104, and only stating $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$ later in Proposition 3.1 at
  line 1386).
- **Note**: On the spherical vector $\phi_{O_2}$, the series defining
  $\phi^\vee_{\mathrm{GL}_2(\mathbb{Z})}$ diverges whenever $\mathrm{Im}(\gamma_1 - \gamma_2) \le 1$,
  including the in-domain boundary parameter $\gamma = (\imath/2, -\imath/2)$ (where
  $\mathrm{Im}(\gamma_1) \ne 0$, $\mathrm{Im}(\gamma_2) \ne 0$, and
  $\mathrm{Im}(\gamma_1 - \gamma_2) = 1$). Moreover, at $\gamma = (\imath/2, -\imath/2)$, the
  Lebesgue integral $F \mapsto \int_{\mathbb{R}} F(n_x)\,\mathrm{d}x$ gives a nonzero
  $\mathrm{GL}_2(\mathbb{R})$-invariant (hence $\mathrm{GL}_2(\mathbb{Z})$-invariant) functional on
  integrable vectors in $\mathrm{Ind}_B^{\mathrm{GL}_2(\mathbb{R})} \chi_\gamma^B$.
- **Lean witnesses and repair** (`Papers/arxiv-2507.09979/GL2ZDistribution.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistContinuity.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistSmooth.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistCyclicity.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistSpectral.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistCuspBounds.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistFourierODE.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistGreen.lean`,
  `Papers/arxiv-2507.09979/GL2ZDistUniqueness.lean`):
  `HeckeBaxter.not_summable_gl2ZDistTermQuot_half_I` proves non-summability of the series
  `(3.17)` on the spherical vector at $\gamma = (\imath/2, -\imath/2)$;
  `HeckeBaxter.lebesguePrincipalFunctional_right_mul` and
  `HeckeBaxter.lebesguePrincipalFunctional_sphericalInduced_ne_zero` verify full
  $\mathrm{GL}_2(\mathbb{R})$-invariance and non-vanishing of the Lebesgue functional at
  $\gamma = (\imath/2, -\imath/2)$; `HeckeBaxter.summable_gl2ZDistTermQuot` and
  `HeckeBaxter.gl2ZDist_eq_cusp_add_tsum` prove absolute convergence and the Corollary 3.1
  cusp-plus-delta decomposition for all continuous $F \in \mathrm{Ind}_B^{\mathrm{GL}_2(\mathbb{R})} \chi_\gamma^B$
  under $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$; `HeckeBaxter.gl2ZDist_ne_zero_of_im_gt_one`
  proves non-vanishing; `HeckeBaxter.gl2ZDist_unique` proves scalar uniqueness of `gl2ZDist` for
  arbitrary finite-order $\mathrm{GL}_2(\mathbb{Z})$-invariant tempered distributions on
  $\mathcal{V}_\gamma^{(t)}$ (`IsSmoothPrincipalSeries`, bounded in $C^k(O_2(\mathbb{R}))$ for any
  $k \in \mathbb{N}$); and `HeckeBaxter.gl2ZDist_unique_of_continuous` provides the order-$0$
  companion for continuous functionals bounded by the $O_2(\mathbb{R})$ supremum norm when
  $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$.

## Source & Attribution

- **Title**: *Global $GL_2$ Hecke-Baxter operator*
- **Author(s)**: Anton A. Gerasimov, Dmitry R. Lebedev, Sergey V. Oblezin
- **Copyright**: Copyright © 2025 Anton A. Gerasimov, Dmitry R. Lebedev, Sergey V. Oblezin
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09979 (`arXiv:2507.09979v2`); arXiv `math.RT` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

- **Namespace**: All declarations live inside `Papers.arxiv_2507_09979.HeckeBaxter`
  (nested in `Papers.arxiv_2507_09979`).
- **Mathematical scope & formalization notes**: The formalization covers all definitions, coset decompositions,
  spherical principal series representations, Eisenstein functions, discrete/Archimedean/global
  Hecke-Baxter operators, theta-series Poisson dualities, congruence-semigroup limits, and
  quotient zeta integrals in Sections 2–5 (including the Appendix) of `arXiv:2507.09979v2`.
  Where the literal preprint formulas require sign, determinant-exponent, convolution-order,
  shift, boundary-orbit, or integration-limit refinements, both the exact amended statements and
  compiling counterexamples to the literal formulas are documented in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2507.09979.lean`](Papers/arxiv_2507_09979/) | Overview | Umbrella export of all 21 formalization modules |
| [`GL1HeckeBaxter.lean`](Papers/arxiv_2507_09979/GL1HeckeBaxter.lean) | Section 2 | $\mathrm{GL}_1$-Eisenstein functions, $Q_s^{\mathrm{GL}_1(\mathbb{Z})}$, $Q_s^{\mathrm{GL}_1(\mathbb{R})}$, $\widehat{Q}_s^{\mathrm{GL}_1}$, Prop. 2.1, Def. 2.1, Prop. 2.2, Riemann split integral, functional equations, congruence limit |
| [`GL2Cosets.lean`](Papers/arxiv_2507_09979/GL2Cosets.lean) | Sections 3 & 4 | Borel subgroup $B(\mathbb{Z}) \le \mathrm{GL}_2(\mathbb{Z})$, Lemma 3.2 ($\mathrm{GL}_2(\mathbb{Z})/B(\mathbb{Z})$), Lemma 4.1 ($\mathrm{GL}_2(\mathbb{Z})\backslash\mathrm{Mat}_2^{(n)}(\mathbb{Z})$), Lemma 4.2 ($\zeta^{\mathrm{GL}_2}(s)$) |
| [`GL2BorelCosets.lean`](Papers/arxiv_2507_09979/GL2BorelCosets.lean) | Sections 4 & 5 | Right and left $B(\mathbb{Z})$-coset factorizations of $\mathrm{Mat}_2^*(\mathbb{Z})$, Appendix Lemma 5.1 (singular orbits in $\mathrm{Mat}_2^{(0)}(\mathbb{Z})$ and stabilizers $\mathrm{St}_I, \mathrm{St}_{II}$) |
| [`GL2Eisenstein.lean`](Papers/arxiv_2507_09979/GL2Eisenstein.lean) | Section 3 | Spherical principal series $(\pi_\gamma, \mathcal{V}_\gamma)$, $O_2$-spherical vector $\phi_{O_2}$, $\mathrm{GL}_2(\mathbb{Z})$-invariant distribution term, Lemma 3.1, Prop. 3.1, Prop. 3.2 |
| [`GL2Theta.lean`](Papers/arxiv_2507_09979/GL2Theta.lean) | Sections 4 & 5 | Archimedean $L$-factor, completed $\mathrm{GL}_2$ zeta function $\xi^{\mathrm{GL}_2}(s \mid \gamma)$, matrix theta constants $\Theta, \Theta^*, \Xi, \widehat{\Theta}$, Poisson duality, functional equations |
| [`GL2HaarMeasure.lean`](Papers/arxiv_2507_09979/GL2HaarMeasure.lean) | Sections 4 & 5 | Bi-invariant Haar measure `gl2Haar` on $\mathrm{GL}_2(\mathbb{R})$, transpose and Gram-involution invariance, upper ($KAN_+$) and lower ($KAN_-$) Iwasawa integration |
| [`GL2Archimedean.lean`](Papers/arxiv_2507_09979/GL2Archimedean.lean) | Section 4 | Godement–Jacquet Gaussian integral on $\mathrm{GL}_2(\mathbb{R})$, Archimedean Hecke-Baxter kernel & operator $Q_s^{\mathrm{GL}_2(\mathbb{R})}$, eigenvalue identity (eq. 4.20) |
| [`GL2Quotient.lean`](Papers/arxiv_2507_09979/GL2Quotient.lean) | Sections 4 & 5 | Proper discontinuity of $\mathrm{GL}_2(\mathbb{Z})$ on $\mathrm{GL}_2(\mathbb{R})$, fundamental domain, quotient Haar measure `gl2QuotientHaar`, Gram involution `gramInvQuot`, $\Theta^{**}$ |
| [`GL2ZDistribution.lean`](Papers/arxiv_2507_09979/GL2ZDistribution.lean) | Section 3 | Borel-quotient Eisenstein series $\Phi_\gamma$, $\mathrm{GL}_2(\mathbb{Z})$-invariant distribution `gl2ZDist` (Lemma 3.1, Cor. 3.1), divergence witness, boundary Lebesgue functional |
| [`GL2ZDistContinuity.lean`](Papers/arxiv_2507_09979/GL2ZDistContinuity.lean) | Section 3 | Principal series vector-space closure, $\mathbb{C}$-linearity & $O_2(\mathbb{R})$ continuity bound of `gl2ZDist`, Iwasawa $O_2$ projection, cusp cutoffs, non-vanishing (`gl2ZDist_ne_zero_of_im_gt_one`) |
| [`GL2ZDistLocalization.lean`](Papers/arxiv_2507_09979/GL2ZDistLocalization.lean) | Section 3 | Disjoint-support $\ell^1$ estimate, cusp limit `exists_tendsto_cuspBump`, uniform cusp-localization `exists_delta_cusp_bound`, Bruhat chart, rational-point bound `exists_rat_neighborhood_bound` |
| [`GL2ZDistSmooth.lean`](Papers/arxiv_2507_09979/GL2ZDistSmooth.lean) | Section 3 | Smooth principal series test space $\mathcal{V}_\gamma^{(t)}$ (`IsSmoothPrincipalSeries`), finite-order $C^k(O_2(\mathbb{R}))$ continuity (`IsSmoothPSBounded`), global continuity, smooth parameter differentiation |
| [`GL2ZDistCyclicity.lean`](Papers/arxiv_2507_09979/GL2ZDistCyclicity.lean) | Section 3 | Principal series Fourier modes `psFourierMode` and $C^\infty(O_2(\mathbb{R}))$ cyclicity/density of $\mathrm{GL}_2(\mathbb{R})$-translates of $\phi_{O_2}$ (`smoothPS_eq_zero_of_orthogonal_translates`) |
| [`GL2ZDistSpectral.lean`](Papers/arxiv_2507_09979/GL2ZDistSpectral.lean) | Section 3 | Upper-half-plane coordinates `uhpGL`, global $\mathrm{GL}_2(\mathbb{R})$ Iwasawa reduction, smooth family `uhpSpherical` with second-order $x,y$-partials and hyperbolic Laplacian PDE |
| [`GL2ZDistCuspBounds.lean`](Papers/arxiv_2507_09979/GL2ZDistCuspBounds.lean) | Section 3 | Joint continuity on $\mathbb{R} \times (0, \infty)$ under finite-order distributions, uniform cusp polynomial bounds (`smoothPS_uhpGL_poly_bound`), and Eisenstein cusp remainder (`gl2Eisenstein_uhpGL_asymptotic`) |
| [`GL2ZDistFourierODE.lean`](Papers/arxiv_2507_09979/GL2ZDistFourierODE.lean) | Section 3 | Automorphic pairing lift `uhpPairFun`, unit-circle normal vanishing, Fourier mode ODE, Euler zero-mode solution (`uhpFourierCoeff_zero_euler`), and leading coefficient $A = 1$ for `gl2ZDist` |
| [`GL2ZDistGreen.lean`](Papers/arxiv_2507_09979/GL2ZDistGreen.lean) | Section 3 | Convexity-barrier exponential decay of non-zero Fourier modes, uniform cusp remainder, Green's identity on fundamental domain $\mathcal{D}_Y$, zero-leading vanishing theorem (`nu_eq_zero_of_zero_leading`) |
| [`GL2ZDistUniqueness.lean`](Papers/arxiv_2507_09979/GL2ZDistUniqueness.lean) | Section 3 | Lemma 3.1 Part 2 finite-order uniqueness (`gl2ZDist_unique` on `IsSmoothPrincipalSeries`), order-$0$ companion (`gl2ZDist_unique_of_continuous`), joint non-vacuity (`gl2ZDist_unique_nonvacuous`) |
| [`GL2DiscreteOp.lean`](Papers/arxiv_2507_09979/GL2DiscreteOp.lean) | Section 4 | Hecke operators $T_n$, discrete Hecke-Baxter operator $Q_s^{\mathrm{GL}_2(\mathbb{Z})}$, spectral zeta $\zeta^{\mathrm{GL}_2}(s \mid \gamma)$, Prop. 4.1 |
| [`GL2GlobalOp.lean`](Papers/arxiv_2507_09979/GL2GlobalOp.lean) | Section 4 | Global kernels $\widehat{Q}_s^{\mathrm{GL}_2}, \tilde{Q}_s^{\mathrm{GL}_2}$, operators on $\mathrm{GL}_2(\mathbb{R})$ and $\mathrm{GL}_2(\mathbb{R})/\mathrm{GL}_2(\mathbb{Z})$, Theorem 4.1, kernel functional equation, congruence limit |
| [`GL2ZetaIntegral.lean`](Papers/arxiv_2507_09979/GL2ZetaIntegral.lean) | Sections 4 & 5 | Quotient theta descent, unfolding of `gl2ZetaQuotientIntegral`, $\mathcal{H}_{\le} / \mathcal{H}_{\ge}$ domain split, Prop. 5.1, singular-orbit Iwasawa integrals $Z_I, Z_{II}$ |

## Correspondence with `arXiv:2507.09979v2`

| Paper Reference (`HBGL2Qv2.tex`) | Primary Lean Declarations (`Papers.arxiv_2507_09979.HeckeBaxter`) |
|:--- |:--- |
| Section 2, eqs. (2.8)–(2.14) | `gl1Eisenstein`, `gl1HeckeRatOp`, `gl1HeckeRatOp_comp`, `gl1HeckeIntOp`, `gl1DiscreteOp` |
| Section 2, eqs. (2.17)–(2.18), Prop. 2.1 | `gl1ArchKernel`, `gl1ArchOp`, `gl1DiscreteOp_gl1Eisenstein`, `gl1ArchOp_gl1Eisenstein` |
| Section 2, Def. 2.1, eqs. (2.21)–(2.25) | `gl1ThetaStar`, `gl1ThetaDoubleStar`, `gl1GlobalKernel`, `gl1GlobalOp` |
| Section 2, Prop. 2.2, eqs. (2.26)–(2.33) | `gl1GlobalOp_gl1Eisenstein`, `completedRiemannZeta_eq_integral_Ioi`, `completedRiemannZeta_eq_split_integral`, `completedRiemannZeta_functional_equation`, `gl1GlobalKernel_functional_equation` |
| Section 2, eqs. (2.36)–(2.41) | `gl1CongruenceOp`, `thetaLevel`, `gl1CongruenceTheta`, `gl1CongruenceKernel`, `tendsto_gl1CongruenceKernel_atTop`, `gl1CongruenceKernel_limit_ne_gl1ArchKernel` |
| Section 3, eqs. (3.7)–(3.12) | `borelChar`, `IsInPrincipalSeries`, `gl2Mobius`, `principalSeriesAction` |
| Section 3, Lemma 3.1 | `sphericalVector`, `sphericalInduced`, `principalSeriesAction_orthogonal_sphericalVector`, `eq_const_mul_sphericalVector_of_orthogonal_invariant`, `principalSeriesAction_gl2ZGenT`/`R`/`S`, `gl2ZDistTerm`, `gl2ZDist`, `gl2ZDist_right_mul`, `gl2ZDist_add`, `gl2ZDist_smul`, `gl2ZDist_o2_bound`, `gl2ZDist_ne_zero_of_im_gt_one`, `IsSmoothPrincipalSeries`, `IsSmoothPSBounded`, `smoothPS_eq_zero_of_orthogonal_translates`, `uhpFourierCoeff_zero_euler`, `nu_eq_zero_of_zero_leading`, `gl2ZDist_unique`, `gl2ZDist_unique_of_continuous`, `gl2ZDist_unique_nonvacuous`, `lebesguePrincipalFunctional` |
| Section 3, Lemma 3.2 | `borelGL2Z`, `PrimitivePair`, `borelCosetRep`, `existsUnique_borelCosetRep`, `gl2ZBorelQuotEquiv` |
| Section 3, Cor. 3.1 & Prop. 3.1 | `gl2ZDistTerm_sphericalInduced`, `summable_gl2ZDistTermQuot`, `gl2ZDist_eq_cusp_add_tsum`, `gl2Eisenstein`, `summable_gl2EisensteinTerm`, `gl2Eisenstein_eq_tsum_sphericalInduced`, `gl2Eisenstein_eq_tsum_borelQuot` |
| Section 3, Prop. 3.2 | `upperHalfPlaneRep`, `gl2Eisenstein_upperHalfPlaneRep`, `gl2Eisenstein_upperHalfPlaneRep_eq_im`, `gl2Eisenstein_upperHalfPlaneRep_eq_im_of_det_one` |
| Section 4, Lemma 4.1 | `UpperTriRepIndex`, `upperTriRepMat`, `card_upperTriRepIndex`, `existsUnique_gl2Z_mul_upperTriRep`, `existsUnique_gl2Z_mul_mat2StarRep` |
| Section 4, Lemma 4.2 | `gl2Zeta`, `summable_gl2Zeta`, `gl2Zeta_eq_riemannZeta_mul`, `gl2Zeta_eq_tsum_sigma` |
| Section 4, Prop. 4.1 | `mat2StarBorelLeftEquiv`, `gl2HeckeOp`, `gl2DiscreteOp`, `gl2ZetaGamma`, `gl2HeckeOp_gl2Eisenstein`, `gl2DiscreteOp_gl2Eisenstein` |
| Section 4, eqs. (4.19)–(4.21) | `gl2Haar`, `gl2ArchKernel`, `gl2ArchOp`, `gl2ArchLFactor`, `gl2ArchOp_gl2Eisenstein` |
| Section 4, Theorem 4.1, eqs. (4.32)–(4.35) | `gl2QuotientHaar`, `gl2GlobalKernel`, `gl2GlobalTildeKernel`, `gl2GlobalOp`, `gl2GlobalOpQuot`, `gl2CompletedZeta`, `gl2GlobalOp_gl2Eisenstein`, `gl2GlobalOpQuot_gl2Eisenstein` |
| Section 4, eqs. (4.36)–(4.44) | `gl2Theta`, `gl2ThetaStar`, `gl2ThetaDoubleStar`, `gl2ThetaHat`, `gl2Theta_nonsing_inv`, `gl2FullKernel_functional_equation`, `congruenceMatSemigroup`, `gl2CongruenceKernel`, `tendsto_gl2CongruenceKernel_atTop` |
| Section 5, Lemma 5.1 | `SingularOrbitRep`, `singularOrbitMat`, `existsUnique_singularOrbitRep`, `stabilizer_betaI_iff`, `stabilizer_betaII_iff` |
| Section 5, Prop. 5.1, eqs. (5.1)–(5.35) | `gl2CompletedZeta_zero_functional_equation`, `gramInvQuot`, `gl2ZetaQuotientIntegral`, `gl2ZetaQuotientIntegral_eq_completedRiemannZeta_mul`, `gl2ZetaQuotientIntegral_add_half`, `gl2ZetaQuotientIntegral_eq_split_quotientGeOne`, `gl2CompletedZeta_trivialRep_eq_split_quotientGeOne`, `orbitII_iwasawa_le_one`, `orbitII_iwasawa_ge_one` |

## Verification

Build and check axioms for the entire formalization from the repository root:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2507_09979'
```
