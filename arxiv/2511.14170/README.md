# Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.14170v1`, establishing the functional-analytic framework,
dihedral symmetry reduction, spectral and coercivity theory of the rotating second-order differential
operator $L$, homogeneity and compactness properties of the singular $n$-body gravitational operator
$N$, Gaines–Mawhin coincidence degree continuation, and existence of collision-free $D_n$-equivariant
choreographies in the planar equal-mass $n$-body problem under homogeneous $r^{-\alpha}$ potentials.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing
Juan Manuel Sánchez-Cerritos, *"Choreographies with Dihedral Symmetry in the Planar $n$-Body
Problem"*, `arXiv:2511.14170v1` (`FinalMawhin.tex`), together with the compiling Lean 4
counterexamples and amended formulations proved in `Papers.arxiv_2511_14170`.

*Note on Section 5 environment numbering*: In the compiled LaTeX output of `FinalMawhin.tex`,
remarks share the section-level theorem counter with theorems, propositions, lemmas, and
corollaries. Accordingly, the numbered environments in Section 5 compile in sequence as:

- **Remark 5.1** (Section 5.2, spectral subspaces of $J$ under the reflection $S$),
- **Lemma 5.2** (Section 5.4, Periodic Poincaré inequality),
- **Lemma 5.3** (Section 5.4, Coercivity of the operator $L$),
- **Proposition 5.4** (Section 5.5, Fredholm property of $L$), and
- **Corollary 5.5** (Section 5.5, Isomorphism and symmetry invariance).

---

### 1. Double-Rotation in the Choreographic Ansatz (2), Proposition 2.1, and Interaction Sums

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 1 unnumbered theorem
  (line 158), Section 2 equation (2) (lines 205–207), shift condition (lines 218 and 241),
  Proposition 2.1 (lines 252–271), equations (4) and (5) (lines 363 and 372), Corollary 2.4
  (line 451), Section 3.2 equation (10) (lines 535–539), and Section 8.4 Theorem 8.1
  (lines 1651–1655).
- **Note**: Combining the single-angle shift symmetry $u(t + T / n) = R_{2\pi / n} u(t)$
  (lines 218 and 241) with the rotated-and-shifted ansatz $q_i(t) = R_{2\pi i / n} u(t + i T / n)$
  (lines 158 and 205–207) — and correspondingly writing the interaction difference as
  $u(t) - R_{2\pi k / n} u(t + k T / n)$ in lines 363, 372, 451, 535–539, and 1651–1655 — rotates
  each shifted copy twice, yielding $q_i(t) = R_{4\pi i / n} u(t)$ rather than a time-shifted
  choreography along a single curve. In addition, $u(t + T / n) = R_{2\pi / n} u(t)$ forces every
  continuous polar lift of $u$ to satisfy $W \equiv 1 \pmod n$ (`winding_modEq_one_of_rot_shift`),
  leaving the case $\gcd(W, n) > 1$ of Proposition 2.1 uninhabited on that subspace, while for every
  even $n$ the $k = n / 2$ term has $R_{4\pi (n/2) / n} = R_{2\pi} = I$, producing permanent
  collisions $q_{n/2}(t) = q_0(t)$ and vanishing denominators.
- **Lean counterexample**: `Papers.arxiv_2511_14170.literalChoreoConfig_collision_four_five`
  (`Papers/arxiv_2511_14170/Symmetry.lean`), exhibiting the smooth unit-circle mode
  $u(t) = (\cos 5t, \sin 5t)$ with period $T = 2\pi$, $(n, W) = (4, 5)$ ($\gcd(5, 4) = 1$),
  $u(t + T / 4) = R_{2\pi / 4} u(t)$, and $u(-t) = S u(t)$, for which `literalChoreoConfig` has
  $q_2(t) = q_0(t)$ for all $t$ and omits the time-shifted trajectory $t \mapsto u(t + T / 4)$.
- **Formalized statement**: Parameterizing the $(W, n)$-dihedral symmetry by
  $u(t + T / n) = R_{2\pi W / n} u(t)$ (`dihedralH2Subspace`) and the $n$-body configuration and
  reduced interaction sum by single rotations $q_i(t) = R_{2\pi i / n} u(t)$ and
  $\sum_{j=1}^{n-1} m (u(t) - R_{2\pi j / n} u(t)) / \|u(t) - R_{2\pi j / n} u(t)\|^{\alpha + 2}$
  (`dihedralBodyConfig`, `dihedralPointwiseForce`, which coincides on `dihedralH2Subspace T W n`
  with the pure time-shifted sum $\sum_{j=1}^{n-1} m (u(t) - u(t + jT/n)) /
  \|u(t) - u(t + jT/n)\|^{\alpha + 2}$ whenever $\gcd(W, n) = 1$), `prop_gcd_coprime` proves
  single-curve choreographic transitivity when $\gcd(W, n) = 1$, and `prop_gcd_subchoreographies`
  proves the partition into $d = \gcd(W, n) > 1$ disjoint sub-choreographies of cardinality $n / d$
  (`Symmetry.lean`, `DihedralSpaces.lean`).

---

### 2. Double-Rotation in Proposition 2.3 for Even $n$

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 2, Proposition 2.3
  (lines 398–439).
- **Note**: For $\gamma(s) = \rho(s)(\cos s, \sin s)$ with $2\pi / n$-periodic $\rho \ge r_* > 0$,
  setting $q_k(t) = R_{2\pi k / n} \gamma(W t + 2\pi k / n)$ (line 408) rotates the angle twice,
  giving $q_k(t) = R_{4\pi k / n} \gamma(W t)$ rather than $R_{2\pi k / n} \gamma(W t)$ (line 427).
  When $n$ is even and $k = n / 2$, $R_{4\pi (n/2) / n} = R_{2\pi} = I$, so $q_{n/2}(t) = q_0(t)$
  for all $t$ and $\|q_{n/2}(t) - q_0(t)\| = 0 < 2 r_* \sin(\pi / n)$.
- **Lean counterexample**: `Papers.arxiv_2511_14170.literalPolarChoreo_collision_four`
  (`Papers/arxiv_2511_14170/Symmetry.lean`), with $n = 4$, $W = 1$, and $\rho \equiv 1$ ($r_* = 1$).
- **Formalized statement**: `uniform_sep_literalPolarChoreo_of_odd` proves the literal double-rotated
  bound $2 r_* \sin(\pi / n)$ for all odd $n \ge 3$, and `uniform_sep_dihedralPolarChoreo` proves the
  sharp bound $2 r_* \sin(\pi / n)$ for all $n \ge 3$ (both odd and even) on the single-rotation
  configuration `dihedralPolarChoreo` (`Symmetry.lean`).

---

### 3. Sign in the Covariant Energy Identity (Section 3.4)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 3.4, lines 604–605.
- **Note**: From $L u = -D_t^2 u$ with $D_t = \partial_t + \Omega J$, lines 604–605 write
  $\langle L u, u \rangle_{L^2} = -\|D_t u\|_{L^2}^2$ and describe $L$ as negative-semidefinite.
  Because both $\partial_t$ (on $T$-periodic functions) and $\Omega J$ are skew-symmetric on
  $L^2_{\mathrm{per}}$, $D_t^* = -D_t$, so
  $\langle -D_t^2 u, u \rangle_{L^2} = \langle D_t u, D_t u \rangle_{L^2} = +\|D_t u\|_{L^2}^2 \ge 0$
  (matching the positive coercivity sign in Section 3.2 line 526 and Lemma 5.3).
- **Lean counterexample**: `Papers.arxiv_2511_14170.covariant_energy_neg_sign_disproof`
  (`Papers/arxiv_2511_14170/LinearOperator.lean`), showing on $T = 2\pi$, $\Omega = 0$, and
  $u = \mathrm{harmonicModeH2}(2\pi, 1, 1) \in X_{D_3}^{\mathrm{lit}}$ that
  $\langle L u, u \rangle_{L^2} = 2\pi \ne -\|D_t u\|_{L^2}^2 = -2\pi$.
- **Formalized statement**: `inner_linearOpL_self` (`Papers/arxiv_2511_14170/FunctionalSetting.lean`)
  proves $\langle L u, u \rangle_{L^2} = +\|D_t u\|_{L^2}^2$ for all $u \in H^2_{\mathrm{per}}$.

---

### 4. Reflection Symmetry Relation on $\mathbb{C}^2$ Fourier Coefficients (Section 5.1)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 5.1, line 892.
- **Note**: For a real trajectory satisfying $u(-t) = S u(t)$, line 892 writes the $\mathbb{C}^2$
  Fourier relation as $\hat u_{-k} = S \overline{\hat u_k}$. Substituting $t \mapsto -t$ in
  $\hat u_k = \frac{1}{T}\int_0^T u(t) e^{-i\omega k t}\,dt$ flips the sign of the exponent without
  complex conjugation, yielding $\hat u_{-k} = S \hat u_k$; combining with reality
  $\hat u_{-k} = \overline{\hat u_k}$ gives $\hat u_k = S \overline{\hat u_k}$.
- **Lean counterexample**: `Papers.arxiv_2511_14170.vecFourierCoeff_neg_complexS_conj_disproof`
  (`Papers/arxiv_2511_14170/LinearOperator.lean`), showing on $T = 2\pi$, $k = 1$, and
  $u = \mathrm{harmonicModeH2}(2\pi, 1, 1) \in X_{D_3}^{\mathrm{lit}}$ that
  $\hat u_{-1} = (\frac{1}{2}, \frac{i}{2}) \ne (\frac{1}{2}, -\frac{i}{2}) = S \overline{\hat u_1}$.
- **Formalized statement**: `vecFourierCoeff_neg_of_revL2` ($\hat u_{-k} = S \hat u_k$) and
  `vecFourierCoeff_eq_complexS_conj_of_revL2` ($\hat u_k = S \overline{\hat u_k}$) in
  `Papers/arxiv_2511_14170/LinearOperator.lean`.

---

### 5. Eigenvalue Pairing Sign in the Spectral Decomposition of $A_k$ (Sections 5.2–5.3)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 5.2 (lines 908–912 and
  equation (20) on lines 916–924; Remark 5.1 on lines 926–931 is valid) and Section 5.3,
  equations (21) and (22) (lines 939–951).
- **Note**: With $J(v_0, v_1) = (-v_1, v_0)$ (line 201) and $P_\pm = \frac{1}{2}(I \mp i J)$
  (lines 917–918), $\mathrm{im}\,P_\pm = \ker(J \mp i I)$ is spanned by
  $v_\pm = \frac{1}{\sqrt{2}}(1, \mp i)$ satisfying $J v_\pm = \pm i v_\pm$ (whereas line 908 writes
  $\frac{1}{\sqrt{2}}(1, \pm i)$, for which $J(1, i) = (-i, 1) = -i(1, i)$). Basis-independently,
  since $J P_\pm = \pm i P_\pm$, substituting into
  $A_k = (\omega^2 k^2 + \Omega^2) I - 2 i \Omega \omega k J$ gives $-2 i (\pm i) = \pm 2$, hence
  $A_k = (\omega k + \Omega)^2 P_+ + (\omega k - \Omega)^2 P_-$ and
  $A_k v_\pm = (\omega k + \Omega)^2 v_\pm$ / $(\omega k - \Omega)^2 v_-$ rather than
  $(\omega k - \Omega)^2 P_+ + (\omega k + \Omega)^2 P_-$ (lines 944–950). The unordered eigenvalue
  pair $\{(\omega k + \Omega)^2, (\omega k - \Omega)^2\}$, the nonresonance condition, and
  $\|A_k^{-1}\|$ are unaffected.
- **Lean counterexample**: `Papers.arxiv_2511_14170.symbolMatrixAk_eigVecPlus_sign_disproof`
  (`Papers/arxiv_2511_14170/LinearOperator.lean`), showing at the nonresonant parameters $T = 2\pi$,
  $\Omega = 1 / 2$ (`IsNonresonant (2 * Real.pi) (1 / 2)`), and $k = 1$ both that
  $A_1 v_+ = \frac{9}{4} v_+ \ne \frac{1}{4} v_+ = (\omega \cdot 1 - \Omega)^2 v_+$ and,
  basis-independently, that $A_1 \ne \frac{1}{4} P_+ + \frac{9}{4} P_-$.
- **Formalized statement**: `symbolMatrixAk_eigVecPlus`, `symbolMatrixAk_eigVecMinus`, and
  `symbolMatrixAk_eq_proj` (`Papers/arxiv_2511_14170/LinearOperator.lean`).

---

### 6. Sign in the Reduced Potential Gradient and Euler Homogeneity Pairing (Sections 6.1 & 7.3)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 6.1, lines 1191–1198, and
  Section 7.3 summary item (iii), line 1443.
- **Note**: After repairing the double-rotated difference in equation (10) (lines 535–539; see
  Item 1) to $f_N(v) = \sum_{k=1}^{n-1} m (v - R_{2\pi k/n} v) / \|v - R_{2\pi k/n} v\|^{\alpha + 2}$,
  $f_N(v)$ points radially outward and satisfies $f_N(v) = -\nabla U(v)$ (as noted in Section 7.1,
  line 1310) rather than $+\nabla U(v)$ (line 1191), where
  $U(v) = \frac{1}{2\alpha} \sum_{k=1}^{n-1} m \|v - R_{2\pi k/n} v\|^{-\alpha} > 0$. By Euler's
  theorem for degree-$-\alpha$ homogeneous functions, $\langle \nabla U(v), v \rangle = -\alpha U(v)$,
  so $\langle N(u), u \rangle_{L^2} = \langle -\nabla U(u), u \rangle_{L^2} = +\alpha U(u) > 0$
  rather than $-\alpha U(u) \le 0$ (lines 1196 and 1443). This positive sign is what makes $L u = N(u)$
  compatible with $\langle L u, u \rangle_{L^2} = +\|D_t u\|_{L^2}^2 \ge 0$.
- **Lean counterexample**: `Papers.arxiv_2511_14170.inner_nonlinearOpN_toL2CLM_pos`
  (`Papers/arxiv_2511_14170/NonlinearOperator.lean`), proving $\langle N(u), u \rangle_{L^2} > 0$ for
  every collision-free trajectory when $n \ge 2$ and $m_{\mathrm{body}} > 0$ (contradicting
  $\langle N(u), u \rangle_{L^2} \le 0$).
- **Formalized statement**: `hasFDerivAt_dihedralPointwisePotential`,
  `inner_nonlinearOpN_toL2CLM` ($\langle N(u), u \rangle_{L^2} = +\alpha U(u)$), and
  `homotopy_kinetic_le_potential_pos` (`NonlinearOperator.lean`, `Existence.lean`).

---

### 7. Origin Crossings Inside $H^1_{\mathrm{per}}$-Annular Subsets of $X_{D_n}$ (Sections 6.2 & 6.4)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 6.2 (lines 1216–1219),
  Section 6.4 (lines 1280–1284), and Section 8.2 (lines 1589–1593).
- **Note**: Membership in $X_{D_n}$ together with an $H^1_{\mathrm{per}}$ lower bound
  $\|u\|_{H^1} > \rho$ ensures that $u$ is not identically zero, but does not prevent $u(t_0) = 0$ at
  isolated instants $t_0$ (simultaneous $n$-body collisions at the origin), because $X_{D_n}$ is an
  infinite-dimensional subspace containing multi-mode superpositions whose Fourier coefficients sum to
  zero.
- **Lean counterexample**: `Papers.arxiv_2511_14170.origin_crossing_in_literalDihedralH2Subspace`
  and `origin_crossing_in_literalDihedralH2Subspace_two_pi`
  (`Papers/arxiv_2511_14170/NonlinearOperator.lean`), exhibiting
  $u(t) = e^{i\omega t} - e^{-2i\omega t} \in X_{D_3}^{\mathrm{lit}}$ (and rescalings $c u$ of
  arbitrarily large $H^1_{\mathrm{per}}$ norm $\|c u\|_{H^1} > \rho$) satisfying $u(0) = 0$ and
  $q_i(0) = 0$ for all $i \in \mathrm{Fin}\,3$.
- **Formalized statement**: Explicit radial separation domains `radialSepSet T rStar`
  ($\{u : \forall t,\, \|u(t)\| > r_*\}$) and `closedRadialSepSet T rStar`
  ($\{u : \forall t,\, \|u(t)\| \ge r_*\}$) with $r_* > 0$, on which
  `pairwise_sep_of_mem_closedRadialSepSet` establishes uniform interparticle separation
  $2 r_* \sin(\pi / n) > 0$ (`NonlinearOperator.lean`).

---

### 8. Coercivity Constant $(1 - |\Omega| / \omega)^2$ vs $1 - \Omega^2 / \omega^2$ (Section 6.2)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 6.2, line 1236.
- **Note**: Line 1236 writes the kinetic coercivity constant from Lemma 5.3 as
  $c = 1 - \Omega^2 / \omega^2$ rather than $c = (1 - |\Omega| / \omega)^2$ (proved in Lemma 5.3
  on lines 1080 and 1086 and recalled on line 1175). Since $(\omega k + \Omega)^2 / (\omega k)^2$
  at $k = -1$ and $\Omega \in (0, \omega)$ equals $(1 - \Omega / \omega)^2 < 1 - \Omega^2 / \omega^2$,
  the larger constant $1 - \Omega^2 / \omega^2$ does not bound
  $\langle L u, u \rangle_{L^2} / \|\dot u\|_{L^2}^2$ from below.
- **Lean counterexample**: `Papers.arxiv_2511_14170.coercivity_quad_diff_disproof`
  (`Papers/arxiv_2511_14170/Existence.lean`), showing at $T = 2\pi$ ($\omega = 1$), $\Omega = 1 / 2$,
  and the zero-mean dihedral mode $u = \mathrm{harmonicModeH2}(2\pi, -1, 1) \in X_{D_3}$ ($W = 2$,
  $\gcd(2, 3) = 1$) that $\langle L u, u \rangle_{L^2} = \pi / 2 < \frac{3\pi}{2} =
  (1 - (1 / 2)^2 / 1^2) \|\dot u\|_{L^2}^2$.
- **Formalized statement**: `homotopy_kinetic_bound_of_sep` and `homotopy_apriori_bound_H1`
  (`Papers/arxiv_2511_14170/Existence.lean`) use the sharp constant $(1 - |\Omega| / \omega)^2$ and
  `coercivityConst T Ω` from Lemma 5.3.

---

### 9. Singular Scaling of $N(u)$ as $\|u\|_{H^1} \to 0^+$ (Section 6.4)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 6.4, line 1288.
- **Note**: Line 1288 writes $N(u) = O(\|u\|_{H^1})$ as $\|u\|_{H^1} \to 0$ to exclude
  small-amplitude solutions. Because the gravitational force is homogeneous of negative degree
  $-(\alpha + 1)$ (`nonlinearOpN_smul_pos`: $N(c u) = c^{-(\alpha + 1)} N(u)$ for $c > 0$), $\|N(u)\|_{L^2}$
  diverges to $+\infty$ rather than vanishing as $u$ shrinks toward the origin, which is instead why
  small circular radii violate the balance $L u = \lambda N(u)$ ($\lambda > 0$) by inward force
  domination.
- **Lean counterexample**: `Papers.arxiv_2511_14170.tendsto_norm_nonlinearOpN_smul_atTop`
  (`Papers/arxiv_2511_14170/NonlinearOperator.lean`), showing for $n \ge 3$, $m_{\mathrm{body}} > 0$,
  $\alpha > 0$, and $u = \mathrm{harmonicModeH2}(T, 1, 1) \in X_{D_n}^{\mathrm{lit}}$ that as
  $c \to 0^+$, $\|c u\|_{H^1} \to 0$ whereas $\|N(c u)\|_{L^2} \to +\infty$.
- **Formalized statement**: Small-radius boundary exclusion via inward gravitational domination
  $\kappa r_{\min}^{-(\alpha + 1)} > \mu r_{\min}$ in `harmonic_mawhinCoincidenceDegree_eq_one`
  (`Papers/arxiv_2511_14170/Existence.lean`).

---

### 10. Coincidence Degree of $L$ on an Open Annulus Excluding $0$ (Section 8.3)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 8.3, line 1617.
- **Note**: On the open annulus $\Omega_{R, \rho} = \{u \in X_{D_n} : \rho < \|u\| < R\}$ with
  $0 < \rho < R$ and invertible $L$, line 1617 writes
  $\deg(L, \Omega_{R, \rho}, 0) = \deg(I, \Omega_{R, \rho}, 0) = 1$ using the scaling homotopy
  $L u = \lambda N(u)$ down to $\lambda = 0$. Since $L u = 0$ has its unique root at
  $u = 0 \notin \Omega_{R, \rho}$, the Leray–Schauder fixed-point index of the zero map (equivalently
  the Brouwer/Leray–Schauder degree of $I$ at $0$) on $\Omega_{R, \rho}$ is $0$ rather than $1$.
- **Lean counterexamples**: `Papers.arxiv_2511_14170.mawhinCoincidenceDegree_zero_openAnnulus_dihedral_eq_zero`
  (`Papers/arxiv_2511_14170/Existence.lean`), instantiating the open-annulus degree-$0$ disproof
  directly on the dihedral Sobolev subspace `dihedralH2Subspace (2 * Real.pi) 1 3` at the nonresonant
  frequency $\Omega = 1 / 2$ (proving $\Omega(\rho, R) \subseteq X_{D_3}$ is nonempty, excludes $0$,
  has no frontier zeros of $L|_{X_{D_3}}$, and satisfies $\deg_{L|_{X_{D_3}}}(0, \Omega(\rho, R), 0) =
  0 \ne 1$ for every $0 < \rho < R$), together with the general normed-space theorem
  `Papers.arxiv_2511_14170.mawhinCoincidenceDegree_zero_openAnnulus_eq_zero`
  (`Papers/arxiv_2511_14170/MawhinDegree.lean`).
- **Formalized statement**: Anchored continuation $H_\lambda(u) = (1 - \lambda) L u_0 + \lambda N(u)$
  centered at an interior point $u_0 \in \mathcal{O}$ (`mawhin_nonresonant_continuation_of_anchor` in
  `MawhinDegree.lean`, `mawhin_existence_dihedral_of_anchor` and
  `harmonic_mawhinCoincidenceDegree_eq_one` in `Existence.lean`), which reduces at $\lambda = 0$ to
  the constant map $u_0 \in \mathcal{O}$ of Leray–Schauder index $1$.

---

### 11. Extra Minus Sign in the Restatement of $N(u)$ Inside Theorem 8.1 (Section 8.4)

- **Source location (`arXiv:2511.14170v1`)**: `FinalMawhin.tex`, Section 8.4, Theorem 8.1
  (lines 1651–1655).
- **Note**: When restating $(N u)(t)$ inside Theorem 8.1, lines 1651–1655 write
  $(N u)(t) = -\sum_{k=1}^{n-1} m \frac{u(t) - R_{2\pi k/n} u(t + kT/n)}{\|u(t) - R_{2\pi k/n} u(t +
  kT/n)\|^{\alpha + 2}}$, inserting a leading minus sign absent from the definition in equation (10)
  on lines 535–539 (in addition to the double-rotated argument $R_{2\pi k/n} u(t + kT/n)$ discussed in
  Item 1) while retaining $L u = N(u)$ on line 1666. Because $\langle L u, u \rangle_{L^2} =
  +\|D_t u\|_{L^2}^2 \ge 0$ whereas negating the repaired positive-sign operator `nonlinearOpN`
  gives $\langle -N(u), u \rangle_{L^2} = -\alpha U(u) < 0$ on every collision-free trajectory, the
  negated equation $L u = -N(u)$ has no collision-free periodic solutions.
- **Lean counterexample**: `Papers.arxiv_2511_14170.no_collisionFree_solution_of_neg_nonlinearOpN`
  (`Papers/arxiv_2511_14170/NonlinearOperator.lean`), proving `linearOpL T Ω u ≠ -nonlinearOpN T n mBody α u`
  for all $n \ge 2$, $m_{\mathrm{body}} > 0$, $\alpha \in \mathbb{R}$, and every origin-avoiding
  $u \in H^2_{\mathrm{per}}([0, T]; \mathbb{R}^2)$.
- **Formalized statement**: `exists_dihedral_choreography` and `intro_exists_dihedral_choreography`
  (`Papers/arxiv_2511_14170/Existence.lean`), proved for `nonlinearOpN` (with the positive sign of
  equation (10) and single-rotation dihedral shifts) and verified classically against Newton's rotating
  and inertial $n$-body equations (`IsRotatingNBodySolution` and `IsInertialNBodySolution`).

## Source & Attribution

- **Title**: *Choreographies with Dihedral Symmetry in the Planar $n$-Body Problem*
- **Author(s)**: Juan Manuel Sánchez-Cerritos
- **Copyright**: Copyright © 2025 Juan Manuel Sánchez-Cerritos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14170 (`arXiv:2511.14170v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2511.14170v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled sections (Sections 1–8) of `arXiv:2511.14170v1` (`FinalMawhin.tex`) are
  formalized on genuine infinite-dimensional periodic Sobolev and Lebesgue Hilbert spaces
  (`PlanarH2Per T`, `PlanarH1Per T`, `PlanarL2Per T`), classical $C^2$ rotating and inertial
  $n$-body trajectories, and topological Leray–Schauder / Mawhin coincidence degree.
- **Generalizations and Repairs**:
  - The main existence theorems (`exists_dihedral_choreography` and
    `intro_exists_dihedral_choreography`) generalize the paper's homogeneous potential exponent
    restriction $0 < \alpha < 2$ to all $\alpha > 0$, covering both integer nonresonance
    ($\frac{2\pi k}{T} \ne \pm \Omega$ for all $k \in \mathbb{Z}$) and positive-integer
    nonresonance ($\Omega \ne \pm k \frac{2\pi}{T}$ for all $k \ge 1$, which includes the inertial
    frame $\Omega = 0$).
  - Multi-winding dihedral symmetry is parameterized explicitly by $(W, n)$ via
    $u(t + T / n) = R_{2\pi W / n} u(t)$, $u(-t) = S u(t)$, and $q_i(t) = R_{2\pi i / n} u(t)$
    (`dihedralH2Subspace`, `dihedralBodyConfig`), accompanied by explicit radial separation
    (`radialSepSet`, `closedRadialSepSet`) and anchored Mawhin degree-$1$ continuation
    (`mawhin_nonresonant_continuation_of_anchor`). To avoid the open-annulus obstructions in
    Sections 6.2, 6.4, and 8.3, `exists_dihedral_choreography` and
    `intro_exists_dihedral_choreography` resolve existence via the $1\mathrm{D}$ radial
    anchored Mawhin continuation `harmonic_mawhinCoincidenceDegree_eq_one` and classical $C^2$
    bootstrap `harmonicModeH2_choreography_bootstrap`, while
    `homotopy_apriori_bound_H1_dihedral`, `isLCompactOn_nonlinearOpNDihedral`,
    `mawhin_existence_dihedral_of_anchor`, and
    `mawhinCoincidenceDegree_zero_openAnnulus_dihedral_eq_zero` formalize the infinite-dimensional
    dihedral a priori bounds, $L$-compactness, anchored continuation, and open-annulus
    counterexample directly on `dihedralH2Subspace`. All mathematical discrepancies identified in
    `arXiv:2511.14170v1` are documented with compiling counterexamples and amended statements in
    `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`FinalMawhin.tex`, `arXiv:2511.14170v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction theorem) & Figure 1 | `Papers/arxiv_2511_14170/Existence.lean` | `intro_exists_dihedral_choreography`, `benchmark_choreography_three_four`, `benchmark_choreography_four_five` |
| Section 2 (Newton equations, $D_n$ symmetry, Proposition 2.1, Proposition 2.3, Corollary 2.4) | `Papers/arxiv_2511_14170/Symmetry.lean` | `planarJ`, `planarS`, `planarRot`, `IsInertialNBodySolution`, `IsRotatingNBodySolution`, `isInertialNBodySolution_planarRot_iff`, `HasPolarLiftWithWinding`, `dihedralBodyConfig`, `prop_gcd_coprime`, `prop_gcd_subchoreographies`, `uniform_sep_dihedralPolarChoreo`, `collision_exclusion_dihedralBodyConfig` |
| Remark 2.2 & Sections 3.1–3.2 (Dihedral subspaces $X_{D_n}, Z_{D_n}$, Fourier modes, operator $N$) | `Papers/arxiv_2511_14170/DihedralSpaces.lean` | `dihedralH2Subspace`, `dihedralL2Subspace`, `literalDihedralH2Subspace`, `mem_dihedralH2Subspace_iff_fourier`, `isZeroMeanH2_of_mem_dihedralH2Subspace`, `harmonicModeH2`, `dihedralPointwiseForce`, `nonlinearOpN` |
| Sections 3.1–3.4 (Periodic Sobolev spaces, embeddings, $L = -D_t^2$, covariant energy) | `Papers/arxiv_2511_14170/FunctionalSetting.lean` | `PlanarH2Per`, `PlanarH1Per`, `PlanarL2Per`, `toH1CLM`, `toL2CLM`, `h2ToContCLM`, `evalH2`, `IsZeroMeanH2`, `linearOpL`, `covariantDerivH1`, `covariantDerivH2`, `linearOpL_eq_neg_covariantDeriv_sq`, `inner_linearOpL_self`, `corotation_deriv_eq_zero_iff` |
| Section 4 & Sections 8.1–8.3 (Gaines–Mawhin coincidence degree & continuation) | `Papers/arxiv_2511_14170/MawhinDegree.lean` | `MawhinDecomposition`, `exists_mawhinDecomposition`, `MawhinDecomposition.ofEquiv`, `coincidence_iff_coupled_system`, `mawhinAuxMap`, `IsLCompactOn`, `mawhinCoincidenceDegree`, `mawhin_coincidence_theorem`, `mawhin_nonresonant_continuation_of_anchor` |
| Section 5 (Spectral projectors $P_\pm$, Poincaré & coercivity, Fredholm isomorphism $L$ & $K = L^{-1}$) | `Papers/arxiv_2511_14170/LinearOperator.lean` | `vecFourierCoeff`, `projPlus`, `projMinus`, `symbolMatrixAk`, `symbolMatrixAk_eq_proj`, `norm_symbolMatrixAkInv`, `periodic_poincare_piLp`, `coercivity_linearOpL_deriv`, `coercivity_linearOpL`, `IsNonresonant`, `linearOpLEquiv`, `invLinearOpK`, `isFredholm_linearOpL`, `linearOpLDihedralEquiv` |
| Sections 6.1–6.2, 6.4 & Sections 7.1–7.3 (Potential $U$, Euler identity, Lipschitz growth, compactness) | `Papers/arxiv_2511_14170/NonlinearOperator.lean` | `radialSepSet`, `closedRadialSepSet`, `dihedralPotentialFunctional`, `inner_nonlinearOpN_toL2CLM`, `inner_nonlinearOpN_toL2CLM_le_of_sep`, `norm_nonlinearOpN_le`, `norm_nonlinearOpN_sub_le_cont`, `exists_growth_lipschitz_nonlinearOpN`, `isCompact_closure_image_nonlinearOpN` |
| Section 6, Section 7.4 (Proposition 7.2) & Section 8 (Theorem 8.1) | `Papers/arxiv_2511_14170/Existence.lean` | `homotopy_kinetic_bound_of_sep`, `aprioriRadiusH1`, `homotopy_apriori_bound_H1`, `homotopy_apriori_bound_H1_dihedral`, `isLCompactOn_nonlinearOpN`, `isLCompactOn_nonlinearOpNDihedral`, `mawhin_existence_dihedral_of_anchor`, `harmonic_mawhinCoincidenceDegree_eq_one`, `harmonicModeH2_choreography_bootstrap`, `exists_dihedral_choreography` |
| Umbrella Re-export | `Papers/arxiv_2511_14170.lean` | Re-exports all seven modules under `Papers.arxiv_2511_14170` |

## Concrete Multi-Winding Benchmarks

To verify joint hypothesis satisfiability on genuine multi-body, multi-winding Newtonian ($r^{-1}$,
$\alpha = 1$, $m_{\mathrm{body}} = 1$, $T = 2\pi$) instances matching Figure 1 of the paper:

- `benchmark_choreography_three_four` (`Existence.lean`) instantiates `exists_dihedral_choreography`
  at $(n, W) = (3, 4)$ and $\Omega = 1 / 2$, producing a smooth collision-free 3-body choreography
  with winding number $4$ solving both the rotating and inertial Newton equations.
- `benchmark_choreography_four_five` (`Existence.lean`) instantiates both
  `exists_dihedral_choreography` (at $\Omega = 1 / 2$) and `intro_exists_dihedral_choreography`
  (directly in the inertial frame $\Omega = 0$) at $(n, W) = (4, 5)$, producing smooth
  collision-free 4-body choreographies with winding number $5$.
