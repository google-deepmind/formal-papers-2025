# Unital Kadison–Schwarz Maps (`arXiv:2509.16368v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Unital Kadison-Schwarz Maps* by Hajir Al Zadjali and Farrukh Mukhamedov
(`arXiv:2509.16368v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero megatheorems or conditional open-conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies and algebraic/numerical formalization notes observed
in the compiled LaTeX source `hzmf-KS-19.7.2025.tex` of *Unital
Kadison-Schwarz Maps* by Hajir Al Zadjali and Farrukh Mukhamedov (`arXiv:2509.16368v1`, DOI
`10.1142/S1230161225500076`). Every item below applies to `arXiv:2509.16368v1` and is accompanied by
a machine-checked counterexample or algebraic comparison theorem in
`Papers/arxiv_2509_16368/PositiveUnitalMaps.lean` or
`Papers/arxiv_2509_16368/ExamplesAndErrata.lean`.

### 1. Section 2, Compiled Equation (2.1) (`hzmf-KS-19.7.2025.tex`, line 229)

- **Source text (`arXiv:2509.16368v1`)**: Displays Choi's normal operator inequalities as
  $$\Phi(X^* X) \ge \Phi(X^*) \Phi(X), \qquad \Phi(X^* X) \ge \Phi(X) \Phi(X^*),$$
  and subsequently refers to unital maps satisfying compiled Equation (2.1) as Kadison–Schwarz maps.
- **Note**: For normal operators ($X^* X = X X^*$), both inequalities coincide and hold for every
  positive unital map (`choi_normal_inequality`). For general non-normal operators $X \in
  M_2(\mathbb{C})$, the standard Kadison–Schwarz inequality is $\Phi(X^* X) \ge \Phi(X)^* \Phi(X)$
  (as defined in Equation (1.2), line 205), which by substituting $X^*$ gives the dual inequality
  $\Phi(X X^*) \ge \Phi(X) \Phi(X^*)$ (`IsKadisonSchwarz.map_mul_star_le`). In contrast, the
  mixed-order inequality $\Phi(X^* X) \ge \Phi(X) \Phi(X^*)$ fails for non-normal $X$ even when
  $\Phi = \mathrm{id}_{M_2(\mathbb{C})}$.
- **Formal verification**: `Papers.arxiv_2509_16368.not_id_mul_star_le_star_mul_self` (with the
  valid normal and dual forms proved in `Papers.arxiv_2509_16368.choi_normal_inequality` and
  `Papers.arxiv_2509_16368.IsKadisonSchwarz.map_mul_star_le`).

### 2. Section 3, Example 1, Compiled Equations (3.8)–(3.9) (`hzmf-KS-19.7.2025.tex`, lines 325–338)

- **Source text (`arXiv:2509.16368v1`)**: For a positive unital map $\Phi$ with diagonal Bloch
  matrix $T = \mathrm{diag}(a_1, a_2, a_3)$, compiled Equation (3.9) writes
  $$\|T\| = \sup_{\|\mathbf{w}\| \le 1} \|(a_1 w_1, a_2 w_2, a_3 w_3)\|
    = \sup_{\|\mathbf{w}\| \le 1} \|\langle \mathbf{a}, \mathbf{w} \rangle\| \le \|\mathbf{a}\|,$$
  and line 337 concludes $\|T\| \le \|\mathbf{a}\| = \sqrt{|a_1|^2 + |a_2|^2 + |a_3|^2} \le 1 +
  \|\boldsymbol{\lambda}\|$ (subsequently invoked on line 541 to bound $k \le
  \frac{1}{\sqrt{2}}(1 + a)$).
- **Note**: While $\|T\| \le \|\mathbf{a}\|$ (`opNorm_diagonal_le_norm`) and $\|T\| \le 1 +
  \|\boldsymbol{\lambda}\|$ (`opNorm_le_one_add_norm_of_isPositiveMap`) both hold, the operator
  norm of $\mathrm{diag}(a_1, a_2, a_3)$ on $\ell^2(\{1,2,3\})$ is $\max\{|a_1|, |a_2|, |a_3|\}$
  rather than $\|\mathbf{a}\| = \sqrt{a_1^2 + a_2^2 + a_3^2}$. For the certified positive unital
  qubit map with $\boldsymbol{\lambda} = 0$ and $\mathbf{a} = (1, 1, 0)$, one has $\|T\| = 1 <
  \sqrt{2} = \|\mathbf{a}\|$ and $1 + \|\boldsymbol{\lambda}\| = 1 < \sqrt{2} = \|\mathbf{a}\|$, so
  both the middle equality in compiled Equation (3.9) and the outer inequality $\|\mathbf{a}\| \le
  1 + \|\boldsymbol{\lambda}\|$ fail.
- **Formal verification**: `Papers.arxiv_2509_16368.opNorm_diagonal_le_norm`,
  `Papers.arxiv_2509_16368.opNorm_le_one_add_norm_of_isPositiveMap`, and
  `Papers.arxiv_2509_16368.exists_positive_diagonal_opNorm_lt_norm_and_gt_one_add_norm`.

### 3. Section 4, Compiled Equations (4.10)–(4.13) (`hzmf-KS-19.7.2025.tex`, lines 388–403)

- **Source text (`arXiv:2509.16368v1`)**: Uses polar/singular-value decomposition of a general real
  $3 \times 3$ Bloch matrix $T$ to write $\Phi(x) = \tilde{U} \Phi_{k_1, k_2, k_3}(x) \tilde{U}^*$
  in compiled Equation (4.13).
- **Note**: Neither the literal output-only conjugation $x \mapsto \tilde{U} \Psi(x) \tilde{U}^*$
  (`unitaryConjMap U 1`, whose Bloch matrix $R_U D_{\mathbf{k}}$ has orthogonal columns since
  $(R_U D_{\mathbf{k}})^{\mathsf{T}} (R_U D_{\mathbf{k}}) = D_{\mathbf{k}}^2$ is diagonal) nor the
  single-unitary channel conjugation $x \mapsto U \Psi(U^* x U) U^*$ (`unitaryConjMap U (star U)`,
  whose Bloch matrix $R_U D_{\mathbf{k}} R_U^{\mathsf{T}}$ is symmetric) can represent general
  unital Kadison–Schwarz qubit maps — for example, the certified Kadison–Schwarz map with
  $\boldsymbol{\lambda} = 0$ and $T = \frac{1}{4}(E_{00} + E_{01})$ is neither column-orthogonal
  nor symmetric. Following C. King and M. B. Ruskai, *Minimal entropy of states emerging from noisy
  quantum channels*, IEEE Trans. Inform. Theory 47 (2001), 192–209, singular value decomposition
  $T = R_1 D_{\mathbf{k}} R_2^{\mathsf{T}}$ with $R_1, R_2 \in \mathrm{SO}(3)$ corresponds to
  two-sided unitary conjugation $x \mapsto U \Phi_{\boldsymbol{\lambda}', \mathbf{k}}(V x V^*) U^*$,
  which preserves unitality, $\|\boldsymbol{\lambda}\|$, and the Kadison–Schwarz property
  (`isKadisonSchwarz_unitaryConj`).
- **Formal verification**: `Papers.arxiv_2509_16368.exists_twoSided_unitaryConj_diagonal` (valid
  two-sided SVD reduction), paired with
  `Papers.arxiv_2509_16368.isSymm_pauliMatrix_oneSided_unitaryConj_diagonal` and
  `Papers.arxiv_2509_16368.not_exists_oneSided_unitaryConj_diagonal_nonSymm`.

### 4. Section 4, Polar Estimation and Case Analysis (`hzmf-KS-19.7.2025.tex`, lines 420–539)

- **Source text (`arXiv:2509.16368v1`)**: For $\boldsymbol{\lambda} = (\lambda, 0, 0)$ with
  $a = |\lambda|$ and $\mathbf{k} = (0, k_2, k_3)$ with $|k_2| = |k_3| = k \ge 0$ (note that after
  the unnumbered `$$...$$` display on line 442, compiled equation numbers `(4.21)`–`(4.39)` are one
  less than the hardcoded prose citations `(4.25)`, `(4.32)`, `(4.33)`, `(4.39)`, `(4.40)`):
  1. Line 420 deduces $\gamma_1 + \gamma_2 + \gamma_3 = 2\pi$ and $\gamma_2 = \pi$ from
     $\gamma_1 = \alpha_2 - \alpha_3$, $\gamma_2 = \alpha_1 - \alpha_3$, $\gamma_3 = \alpha_1 -
     \alpha_2$ (whereas $(\alpha_2 - \alpha_3) + (\alpha_1 - \alpha_3) + (\alpha_1 - \alpha_2) =
     2(\alpha_1 - \alpha_3)$ leaves $\gamma_2$ unconstrained), and passing from compiled Equations
     (4.15) and (4.17) to (4.18)–(4.20) replaces $\sin \gamma_1$ simultaneously by $+1$ when
     bounding the left-hand side from above and the right-hand side from below, producing the
     objective $F(x,y)$ in compiled Equation (4.20).
  2. In Case 2, Subcase 1 ($a^2 - k^2 > 0$, lines 476–481), compiled Equation (4.28) writes
     $F(x_c, 0) = \frac{1}{2\sqrt{(4k^2 + (a^2 - k^2)^2)^3}} + \frac{a^2 - k^2}{2}$ and compiled
     Equation (4.29) concludes $m_2 = \max_{[0,1]} F(x, 0) = F(1) = a^2 - k^2$, whereas direct
     substitution of $x_c = \frac{1}{2} + \frac{a^2 - k^2}{2\sqrt{D}}$ and
     $x_c(1 - x_c) = k^2 / D$ (with $D = 4k^2 + (a^2 - k^2)^2$) gives
     $F(x_c, 0) = \frac{\sqrt{4k^2 + (a^2 - k^2)^2} + a^2 - k^2}{2} > a^2 - k^2$ for $k > 0$.
     Similarly, in Subcase 2 ($a^2 - k^2 < 0$, lines 482–486), compiled Equation (4.30) states
     $m_3 = \max_{[0,1]} F(x, 0)$ (`paperM3`).
  3. Line 532 states $m_1 > m_2$ and $m_1 > m_3$ across the respective subcases (where $m_1$ is
     compiled Equation (4.22)).
  4. In Case 3 ($x + y = 1$, lines 492–523), squaring compiled Equation (4.32) gives the quadratic
     (compiled Equation 4.34) with constant term $q_{\mathrm{true}} = k^2 (1 + a)^2 / D$, whereas
     compiled Equation (4.36) writes $q = k^2 (1 + a) / D$ (omitting one factor of $1 + a$),
     propagating into $m_4$ in compiled Equation (4.38) [cited as `(4.39)` in Theorem 4.6].
- **Note**: For the family $\Phi_{(\lambda, 0, 0), \mathrm{diag}(0, k_2, k_3)}$ with $|k_2| =
  |k_3| = k \ge 0$, the exact necessary and sufficient condition for the Kadison–Schwarz inequality
  is simply $2k^2 + |\lambda| \le 1$, proved in `isKadisonSchwarz_lambda1_diag023_iff`. Because
  $m_1 = k^2 + a$, the hypothesis $\max\{m_1, m_4\} \le 1 - k^2$ in Theorem 4.6 (compiled Eq. 4.39,
  cited in prose as Theorem 4.2 / Eq. 4.40) already entails $k^2 + |\lambda| \le 1 - k^2$, i.e.,
  $2k^2 + |\lambda| \le 1$, so Theorem 4.6 holds as a sufficient condition (`theorem_4_6_paper`),
  while the relaxed function $F(x,y)$ can strictly exceed $1 - k^2$ even on genuine Kadison–Schwarz
  maps.
- **Formal verification**:
  - Over-relaxation of $F(x,y)$ on a genuine KS map ($a = 1/2, k = 1/2$):
    `Papers.arxiv_2509_16368.exists_paperF_gt_one_sub_sq_of_isKadisonSchwarz`.
  - Case 2, Subcase 1 on a certified non-TP KS map ($a = 1/2, k = 1/4$):
    `Papers.arxiv_2509_16368.paperCase2Subcase1_lt_actual`.
  - Compiled Eq. (4.30) and line 532 comparison $m_1 < m_3 < F(1/5, 0)$ on a certified KS map
    ($a = 0, k = 1/2$): `Papers.arxiv_2509_16368.paperM1_lt_paperM3_at_zero_half`.
  - Case 3 constant term $q$ ($a = 1/2, k = 1/2$, compiled Eqs. 4.34 & 4.36):
    `Papers.arxiv_2509_16368.case3_quadratic_constant_term_ne_paperQ`.
  - Exact necessary-and-sufficient criterion and Theorem 4.6 sufficiency:
    `Papers.arxiv_2509_16368.isKadisonSchwarz_lambda1_diag023_iff` and
    `Papers.arxiv_2509_16368.theorem_4_6_paper`.

### 5. Section 5, Examples 2 & 3 (`hzmf-KS-19.7.2025.tex`, lines 544–589, Figures 1–3)

- **Source text (`arXiv:2509.16368v1`)**:
  1. Example 2 ($a = 1$, lines 544–565, `2.png`): substitutes $a = 1$ into $m_4$ to obtain
     Equation (5.2), discards $m_1 = k^2 + 1$ after observing $k^2 + 1 \le 1 - k^2 \implies k = 0$,
     and plots the region $m_4(k) \le 1 - k^2$ ($0 \le k \lesssim 0.67$) in Figure 1 as a
     Kadison–Schwarz region for $\Phi_{(0, k_2, k_3)}$ when $a = 1$.
  2. Example 3 ($a = 1/2$, lines 566–589, `3.png`, `4.png`): displays a specialized expression for
     $m_4(k)$ in Equation (5.4), verifies $m_4(k) < m_1 = k^2 + 1/2$ on $[0, 3\sqrt{2}/4]$, and
     obtains the Kadison–Schwarz region $k^2 + 1/2 \le 1 - k^2$ ($0 \le k \le 1/2$).
- **Note**:
  1. Neither Equation (5.2) nor Equation (5.4) equals the literal specialization of compiled
     Equation (4.38) (`paperM4`) at $a = 1$ or $a = 1/2$.
  2. More importantly, in Example 2 ($|\lambda| = 1$), $\max\{m_1, m_4\} \le 1 - k^2$ requires
     *both* $m_1 \le 1 - k^2$ and $m_4 \le 1 - k^2$; discarding $m_1$ drops a necessary condition.
     Indeed, by Theorem 3.2 (`isPositiveMap_realUnitalPauliMap_iff`), whenever $|\lambda| = 1$ and
     $|k_2| = k > 0$, choosing Bloch vectors near $(-\mathrm{sgn}(\lambda), 0, 0)$ violates
     $\|T \mathbf{w}\| \le 1 + \langle \boldsymbol{\lambda}, \mathbf{w} \rangle$, so $\Phi$ is not
     even a positive map (and hence not Kadison–Schwarz) for any $k > 0$.
  3. By contrast, in Example 3 ($|\lambda| = 1/2$), both the inequality $m_4(k) < k^2 + 1/2$ of
     Equation (5.4) / Figure 2 on $[0, 3\sqrt{2}/4]$ and the resulting Kadison–Schwarz region
     $0 \le k \le 1/2$ of Equation (5.5) / Figure 3 hold as stated.
- **Formal verification**:
  - Discrepancies between Equations (5.2)/(5.4) and compiled Equation (4.38):
    `Papers.arxiv_2509_16368.example1M4_ne_paperM4_one` and
    `Papers.arxiv_2509_16368.example2M4_ne_paperM4_half`.
  - Failure of positivity and KS for $|\lambda| = 1$ and $k > 0$ (Example 2 / Figure 1):
    `Papers.arxiv_2509_16368.not_isPositiveMap_of_abs_lam_eq_one_pos_k` and
    `Papers.arxiv_2509_16368.not_isKadisonSchwarz_of_abs_lam_eq_one_pos_k`.
  - Validity of Example 3 ($a = 1/2$, Figures 2 & 3):
    `Papers.arxiv_2509_16368.example2M4_lt_paperM1` and
    `Papers.arxiv_2509_16368.example2_isKadisonSchwarz_iff`.

### 6. Section 6, Example 4 (`hzmf-KS-19.7.2025.tex`, lines 634–653)

- **Source text (`arXiv:2509.16368v1`)**: Chooses parameters $\lambda = 1$ and $k = 0.6$ (from
  Example 2) to illustrate Proposition 6.1, concludes that $W_\Phi = (I \otimes
  \Phi)(|\psi^+\rangle\langle\psi^+|)$ is an entanglement witness, and reports the eigenvalues of
  $W_\Phi$ as $\{1.28102, 1.00000, 0.00000, -0.28102\}$.
- **Note**:
  1. Because $|\lambda| = 1$ and $k = 3/5 > 0$, the map $\Phi$ with $\lambda = 1, k = 3/5$ is
     neither positive nor Kadison–Schwarz, and $W_\Phi$ is **not** an entanglement witness: on the
     separable product state $\rho_A \otimes \rho_B$ with $\rho_A = \frac{1}{2}\mathbb{I} -
     \frac{2}{5}\sigma_1 + \frac{3}{10}\sigma_2$ and $\rho_B = \frac{1}{2}\mathbb{I} +
     \frac{1}{2}\sigma_2$, one has $\mathrm{Tr}(W_\Phi (\rho_A \otimes \rho_B)) = -1/25 < 0$.
  2. In addition, for every unital map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$, the normalized
     Bell projector $|\psi^+\rangle\langle\psi^+|$ yields $\mathrm{Tr}(W_\Phi) = 1$, whereas the
     reported eigenvalues sum to $2 = \mathrm{Tr}(2 W_\Phi)$ (omitting the $1/2$ normalization
     factor of $|\psi^+\rangle\langle\psi^+|$).
  3. Replacing $(\lambda, k) = (1, 3/5)$ with $(\lambda, k) = (1/2, 1/2)$ from Example 3 gives an
     explicit unital, non-trace-preserving Kadison–Schwarz map (`nonTPKSWitnessMap`) that is not
     completely positive and whose Choi operator $W_\Phi$ is a certified entanglement witness under
     Proposition 6.1.
- **Formal verification**: `Papers.arxiv_2509_16368.not_isPositiveMap_sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.not_isKadisonSchwarz_sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.not_isEntanglementWitness_choiWitness_sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.mtrace_choiWitness_unital_eq_one`, and
  `Papers.arxiv_2509_16368.mtrace_choiWitness_sec6PaperExampleMap_eq_one`, paired with the genuine
  non-trace-preserving witness `Papers.arxiv_2509_16368.isEntanglementWitness_choiWitness_nonTPKSWitnessMap`.

## Source & Attribution

- **Title**: *Unital Kadison-Schwarz Maps*
- **Author(s)**: Hajir Al Zadjali, Farrukh Mukhamedov
- **Copyright**: Copyright © 2025 Hajir Al Zadjali, Farrukh Mukhamedov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16368 (`arXiv:2509.16368v1`); DOI: https://doi.org/10.1142/S1230161225500076; Open Syst. & Inform. Dyn. 32(2025), 2550007
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

Every formalizable definition, lemma, theorem, corollary, proposition, and analytical example in the
compiled preprint `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`,
including Figures 1–3) is formalized inside `namespace Papers.arxiv_2509_16368` on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`CStarMatrix (Fin 2) (Fin 2) ℂ`,
`EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ`, `TauCeti.pauli`, `TauCeti.pauliRotation`,
and `Matrix.FullSVD`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the preprint exhibits algebraic or numerical statement discrepancies (such as the one-sided vs.
two-sided SVD unitary conjugation in Section 4, the polar-coordinate estimation in compiled
Equations (4.15) and (4.17)–(4.38), and the $a = 1$ specialization in global Examples 2 and 4), we prove both
the exact valid mathematical characterizations (in particular, the sharp necessary-and-sufficient
condition $2k^2 + |\lambda| \le 1$ in `isKadisonSchwarz_lambda1_diag023_iff`, Theorem 4.6
sufficiency in `theorem_4_6_paper`, and a concrete non-trace-preserving unital Kadison–Schwarz
entanglement witness in `isEntanglementWitness_choiWitness_nonTPKSWitnessMap`) and machine-checked
counterexamples documented in `## Formalization Notes`.

## Module Architecture

- [`Papers/arxiv_2509_16368.lean`](Papers/arxiv_2509_16368/): Top-level export module.
- [`PauliBasis.lean`](Papers/arxiv_2509_16368/PauliBasis.lean): Operator-algebraic predicates (`IsPositiveMap`,
  `IsUnitalMap`, `IsKPositive`, `IsCompletelyPositive`, `IsKadisonSchwarz`), convexity and
  two-sided unitary invariance of Kadison–Schwarz maps, Pauli basis $\{\mathbb{I}, \sigma_1,
  \sigma_2, \sigma_3\}$ of $M_2(\mathbb{C})$, Bloch-ball positivity criteria, and the $4 \times 4$
  affine-Bloch parametrization of unital qubit maps.
- [`PositiveUnitalMaps.lean`](Papers/arxiv_2509_16368/PositiveUnitalMaps.lean): Choi's normal operator inequality,
  Kadison's self-adjoint inequality, strictness of the positivity hierarchy
  $CP = P_d \subset \dots \subset P_2 \subsetneq KS \subsetneq P_1$ on $M_2(\mathbb{C})$, Lemma 3.1
  (real Bloch parameters), Theorem 3.2 (Bloch-ball positivity characterization), Corollary 3.3
  (norm bounds $\|T\| \le 1 + \|\boldsymbol{\lambda}\|$ and $\|\boldsymbol{\lambda}\| \le 1$), and
  Example 1.
- [`KadisonSchwarzMaps.lean`](Papers/arxiv_2509_16368/KadisonSchwarzMaps.lean): Theorem 4.1 (exact Pauli-coordinate
  characterization of unital Kadison–Schwarz maps on $M_2(\mathbb{C})$), Remark 4.2 (bistochastic
  $\boldsymbol{\lambda} = 0$ specialization), and the King–Ruskai two-sided unitary SVD reduction
  to diagonal Bloch matrices.
- [`DiagonalKadisonSchwarz.lean`](Papers/arxiv_2509_16368/DiagonalKadisonSchwarz.lean): Polar boundary functions $F(x,y)$,
  $m_1$, $m_3$, $m_4$, Case 1 boundary maximum, exact coordinate formula for
  $\Phi_{(\lambda,0,0), \mathrm{diag}(0, k_2, k_3)}$, the sharp necessary-and-sufficient criterion
  $2k^2 + |\lambda| \le 1$ (`isKadisonSchwarz_lambda1_diag023_iff`), and Theorem 4.6
  (`theorem_4_6_paper`, cited in prose as Theorem 4.2).
- [`EntanglementWitness.lean`](Papers/arxiv_2509_16368/EntanglementWitness.lean): Bipartite qubit algebra
  $M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$, maximally entangled Bell state
  $|\psi^+\rangle\langle\psi^+|$, Choi witness $W_\Phi$, separable and entangled states, and
  Proposition 6.1 (`choiWitness_isEntanglementWitness`).
- [`ExamplesAndErrata.lean`](Papers/arxiv_2509_16368/ExamplesAndErrata.lean): Section 5 Example 3 ($a = 1/2$, Figures 2 &
  3), explicit non-trace-preserving unital Kadison–Schwarz entanglement witness
  (`nonTPKSWitnessMap`, $\lambda = 1/2, k = 1/2$), and machine-checked counterexamples for every
  item in `## Formalization Notes` (including Section 5 Example 2 and Section 6 Example 4).

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Sec. 2 Preliminaries: positive, unital, $k$-positive, CP, KS maps (`hzmf-KS-19.7.2025.tex:216-230`) | `IsPositiveMap`, `IsUnitalMap`, `IsKPositive`, `IsCompletelyPositive`, `IsKadisonSchwarz`, `isPositiveMap_iff_star_mul_self` | Defined for general $\mathbb{C}$-linear maps $\Phi : A \to B$ between unital C\*-algebras (`CStarAlgebra`, `PartialOrder`, `StarOrderedRing`), generalizing finite-dimensional $\mathcal{B}(\mathcal{H}_d)$ | Exact match on all five operator-map predicates and the $\Phi(x^* x) \ge 0$ positivity equivalence | `CStarMatrix`, `CompletelyPositiveMap` | Polymorphic C\*-algebra carriers; equivalence with `Mathlib` `A →CP B` proved in `isCompletelyPositive_iff_exists_completelyPositiveMap` | `GENERALIZES` |
| Sec. 2 Kadison & Choi inequalities, compiled Eq. (2.1) (`hzmf-KS-19.7.2025.tex:225-230`) | `kadison_inequality`, `choi_normal_inequality`, `IsKadisonSchwarz.map_mul_star_le`, `not_id_mul_star_le_star_mul_self` | `Φ : CStarMatrix n n ℂ →ₗ[ℂ] B` unital and positive, with `IsSelfAdjoint X` (Kadison) or `IsStarNormal` (Choi) | Proves $\Phi(X^2) \ge \Phi(X)^2$ for self-adjoint $X$, both $\Phi(X^* X) \ge \Phi(X^*)\Phi(X)$ and $\Phi(X X^*) \ge \Phi(X)\Phi(X^*)$ for normal $X$, dual $\Phi(X X^*) \ge \Phi(X)\Phi(X^*)$ for KS maps, and refutes $\Phi(X^* X) \ge \Phi(X)\Phi(X^*)$ for non-normal $X$ | `CStarMatrix`, `IsSelfAdjoint`, `IsStarNormal` | Genuine matrix C\*-algebra order; non-normal compiled Eq. (2.1) discrepancy documented in `## Formalization Notes` §1 | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 2 Positivity hierarchy compiled Eq. (2.2), convexity & unitary invariance (`hzmf-KS-19.7.2025.tex:234-240`) | `isCompletelyPositive_iff_isKPositive_card`, `isKPositive_mono`, `isKPositive_two_implies_isKadisonSchwarz`, `exists_isPositiveMap_not_isKadisonSchwarz`, `exists_isKadisonSchwarz_not_isKPositive_two`, `convex_isKadisonSchwarz`, `isKadisonSchwarz_unitaryConj` | Unital linear maps on C\*-algebras and `QubitMat` (`CStarMatrix (Fin 2) (Fin 2) ℂ`) | Proves $CP = P_d \subset \dots \subset P_2 \subset KS \subset P_1$, strictness $P_2 \subsetneq KS \subsetneq P_1$ on $M_2(\mathbb{C})$, convexity of $\mathcal{KS}$, and invariance under $x \mapsto U \Phi(V x V^*) U^*$ | `CStarMatrix`, `unitary`, `transposeQubitMap` | Concrete witnesses on $M_2(\mathbb{C})$ (transpose map and $\Phi_{0, \mathrm{diag}(4/7, 4/7, 0)}$) verify strict inclusions | `FAITHFUL` |
| Sec. 3 Pauli basis, Bloch positivity & Eqs. (3.1)–(3.4) (`hzmf-KS-19.7.2025.tex:248-285`) | `pauliX`, `pauliY`, `pauliZ`, `pauliCombine`, `pauliEquiv`, `isSelfAdjoint_pauliCombine_iff`, `pauliCombine_nonneg_iff`, `pauliBlockMatrix`, `isUnitalMap_iff_exists_pauliBlockMatrix`, `eq_unitalPauliMap_of_unital`, `isTracePreserving_unitalPauliMap_iff` | Arbitrary $A \in M_2(\mathbb{C})$ and linear maps $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ | Linear isomorphism $M_2(\mathbb{C}) \simeq \mathbb{C} \times \mathbb{C}^3$, self-adjointness and positivity iff real $(w_0, \mathbf{w})$ with $\|\mathbf{w}\| \le w_0$, unique $4 \times 4$ block matrix representation of unital maps, and trace-preservation iff $\boldsymbol{\lambda} = 0$ | `TauCeti.pauli`, `QubitMat`, `EuclideanSpace ℝ (Fin 3)` | Built directly on `TauCeti.pauli` and `CStarMatrix.nonneg_iff_posSemidef` | `FAITHFUL` |
| Sec. 3 Lemma 3.1 (`hzmf-KS-19.7.2025.tex:286-288`) | `real_params_of_adjointPreserving_unital`, `exists_realUnitalPauliMap_of_adjointPreserving_unital` | `Φ : QubitMat →ₗ[ℂ] QubitMat` satisfying `IsUnitalMap Φ` and `∀ x, Φ (star x) = star (Φ x)` | Every entry of `pauliLambda Φ` and `pauliMatrix Φ` has zero imaginary part, so $\Phi = \Phi_{\boldsymbol{\lambda}, T}$ with $\boldsymbol{\lambda} \in \mathbb{R}^3$ and $T \in M_3(\mathbb{R})$ | `QubitMat`, `realUnitalPauliMap`, `EuclideanSpace ℝ (Fin 3)`, `Matrix (Fin 3) (Fin 3) ℝ` | Exact match on binders and conclusion | `FAITHFUL` |
| Sec. 3 Theorem 3.2 (`hzmf-KS-19.7.2025.tex:290-301`) | `isPositiveMap_realUnitalPauliMap_iff`, `isPositiveMap_unital_iff` | Unital linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ | $\Phi$ is positive iff $\boldsymbol{\lambda}, T$ are real and $\|T \mathbf{w}\| \le 1 + \langle \boldsymbol{\lambda}, \mathbf{w} \rangle$ for all $\mathbf{w} \in \mathbb{R}^3$ with $\|\mathbf{w}\| \le 1$ | `IsPositiveMap`, `realUnitalPauliMap`, `Matrix.toEuclideanLin` | Handles $w_0 = 0$ boundary rays as well as normalized $w_0 > 0$ Bloch vectors | `FAITHFUL` |
| Sec. 3 Corollary 3.3 (`hzmf-KS-19.7.2025.tex:303-323`) | `opNorm_le_one_add_norm_of_isPositiveMap`, `norm_lambda_le_one_of_isPositiveMap` | Positive unital map $\Phi = \Phi_{\boldsymbol{\lambda}, T}$ on $M_2(\mathbb{C})$ | Operator norm bound $\|T\| \le 1 + \|\boldsymbol{\lambda}\|$ on $\ell^2(\{1,2,3\})$ and Euclidean shift bound $\|\boldsymbol{\lambda}\| \le 1$ | `Matrix.toEuclideanCLM`, `EuclideanSpace ℝ (Fin 3)` | Uses canonical continuous-linear-map operator norm `‖Matrix.toEuclideanCLM (𝕜 := ℝ) T‖` | `FAITHFUL` |
| Sec. 3 Example 1, compiled Eqs. (3.8)–(3.9) (`hzmf-KS-19.7.2025.tex:325-338`) | `opNorm_diagonal_le_norm`, `opNorm_le_one_add_norm_of_isPositiveMap`, `exists_positive_diagonal_opNorm_lt_norm_and_gt_one_add_norm` | Diagonal Bloch matrix $T = \mathrm{diag}(a_1, a_2, a_3)$ of a positive unital map | Proves $\|T\| \le \|\mathbf{a}\|$ and $\|T\| \le 1 + \|\boldsymbol{\lambda}\|$, and exhibits a certified positive unital map ($\boldsymbol{\lambda} = 0, \mathbf{a} = (1, 1, 0)$) where both $\|T\| < \|\mathbf{a}\|$ and $1 + \|\boldsymbol{\lambda}\| < \|\mathbf{a}\|$ | `Matrix.diagonal`, `Matrix.toEuclideanCLM`, `IsPositiveMap` | Both the middle equality in compiled Eq. (3.9) and the outer claim $\|\mathbf{a}\| \le 1 + \|\boldsymbol{\lambda}\|$ refuted in `## Formalization Notes` §2 | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 4 Theorem 4.1 & Remark 4.2 (`hzmf-KS-19.7.2025.tex:343-382`) | `isKadisonSchwarz_realUnitalPauliMap_iff`, `isKadisonSchwarz_unital_iff`, `isKadisonSchwarz_bistochastic_iff` | Unital linear map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ (and $\boldsymbol{\lambda} = 0$ in Remark 4.2) | Exact necessary-and-sufficient Pauli-coordinate inequalities (4.1) and (4.2) for all $(w_0, \mathbf{w}) \in \mathbb{C} \times \mathbb{C}^3$, plus reality of $(\boldsymbol{\lambda}, T)$ | `IsKadisonSchwarz`, `crossProduct`, `dotProduct`, `cvecNormSq` | Full bidirectional proof on canonical `Mathlib` `crossProduct` and `dotProduct` | `FAITHFUL` |
| Sec. 4 SVD diagonalization compiled Eqs. (4.9)–(4.14) (`hzmf-KS-19.7.2025.tex:384-408`) | `exists_twoSided_unitaryConj_diagonal`, `isSymm_pauliMatrix_oneSided_unitaryConj_diagonal`, `not_exists_oneSided_unitaryConj_diagonal_nonSymm` | Arbitrary real-parameterized unital map $\Phi_{\boldsymbol{\lambda}, T}$ on $M_2(\mathbb{C})$ | Proves two-sided unitary SVD reduction $\Phi(x) = U \Phi_{\boldsymbol{\lambda}', \mathrm{diag}(\mathbf{k})}(V x V^*) U^*$ preserving $\|\boldsymbol{\lambda}'\| = \|\boldsymbol{\lambda}\|$ and `IsKadisonSchwarz`, and refutes both literal `unitaryConjMap U 1` and `unitaryConjMap U (star U)` on a certified KS map | `Matrix.canonicalFullSVD`, `TauCeti.pauliRotation`, `TauCeti.SU2.toSO3_surjective` | Uses `PaperLib` SVD and `TauCeti` $\mathrm{SU}(2) \to \mathrm{SO}(3)$ surjectivity; one-sided vs. two-sided SVD documented in `## Formalization Notes` §3 | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 4 Polar boundary Cases 1–3 & Theorem 4.6 (`hzmf-KS-19.7.2025.tex:410-541`) | `paperF`, `paperM1`, `paperM3`, `paperM4`, `paperF_zero_le_paperM1`, `isKadisonSchwarz_lambda1_diag023_iff`, `theorem_4_6_paper`, `exists_paperF_gt_one_sub_sq_of_isKadisonSchwarz`, `paperCase2Subcase1_lt_actual`, `paperM1_lt_paperM3_at_zero_half`, `case3_quadratic_constant_term_ne_paperQ` | $\boldsymbol{\lambda} = (\lambda, 0, 0)$ and $|k_2| = |k_3| = k$ (plus $\max\{m_1, m_4\} \le 1 - k^2$ in `theorem_4_6_paper`) | Proves the sharp equivalence `IsKadisonSchwarz Φ ↔ 2 * k ^ 2 + \lvert lam \rvert ≤ 1`, deduces Theorem 4.6 sufficiency, and proves counterexamples on certified KS maps to the polar over-relaxation and Cases 2–3 algebra | `realUnitalPauliMap`, `Matrix.diagonal`, `IsKadisonSchwarz`, `paperM3` | Inhabited by non-TP KS maps ($\lambda = 1/2, k \in [0, 1/2]$); polar/Cases 2–3 formalization notes documented in `## Formalization Notes` §4 | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 5 Example 2 ($a = 1$), Eqs. (5.1)–(5.3) & Fig. 1 (`hzmf-KS-19.7.2025.tex:544-565`) | `example1M4`, `example1M4_ne_paperM4_one`, `not_isPositiveMap_of_abs_lam_eq_one_pos_k`, `not_isKadisonSchwarz_of_abs_lam_eq_one_pos_k` | $|\lambda| = 1$ and $|k_2| = |k_3| = k > 0$ | Proves Eq. (5.2) differs from `paperM4 1 k` and that $\Phi$ fails positivity (hence fails KS) for every $k > 0$ when $|\lambda| = 1$ | `realUnitalPauliMap`, `IsPositiveMap`, `IsKadisonSchwarz` | Discrepancy from dropping $m_1 \le 1 - k^2$ documented in `## Formalization Notes` §5 | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 5 Example 3 ($a = 1/2$), Eqs. (5.4)–(5.5) & Figs. 2–3 (`hzmf-KS-19.7.2025.tex:566-589`) | `example2M4`, `example2M4_lt_paperM1`, `example2_isKadisonSchwarz_iff`, `example2M4_ne_paperM4_half` | $|\lambda| = 1/2$, $|k_2| = |k_3| = k \ge 0$ (and $k \le 3\sqrt{2}/4$ for Fig. 2) | Proves $m_4(k) < k^2 + 1/2$ on $[0, 3\sqrt{2}/4]$ and `IsKadisonSchwarz Φ ↔ k ≤ 1 / 2`, while noting Eq. (5.4) differs algebraically from `paperM4 (1/2) k` | `realUnitalPauliMap`, `IsKadisonSchwarz` | Analytical verification of both Figure 2 (`3.png`) and Figure 3 (`4.png`) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Sec. 6 Proposition 6.1 (`hzmf-KS-19.7.2025.tex:595-632`) | `choiWitness_isEntanglementWitness_of_positive`, `choiWitness_isEntanglementWitness` | `Φ : QubitMat →ₗ[ℂ] QubitMat` satisfying `IsKadisonSchwarz Φ` (or `IsPositiveMap Φ`) and `¬ IsCompletelyPositive Φ` | `choiWitness Φ` is Hermitian, satisfies $\mathrm{Tr}(W_\Phi \rho_{\mathrm{sep}}) \ge 0$ for all separable bipartite states, and satisfies $\mathrm{Re}\,\mathrm{Tr}(W_\Phi \rho_{\mathrm{ent}}) < 0$ for some entangled pure state | `BipartiteMat`, `bellPlusProj`, `choiWitness`, `IsSeparableState`, `IsEntangledState`, `IsEntanglementWitness` | Jointly inhabited by the non-TP unital KS map `nonTPKSWitnessMap` in `isEntanglementWitness_choiWitness_nonTPKSWitnessMap` | `FAITHFUL` |
| Sec. 6 Example 4 (`hzmf-KS-19.7.2025.tex:634-653`) | `nonTPKSWitnessMap`, `isEntanglementWitness_choiWitness_nonTPKSWitnessMap`, `sec6PaperExampleMap`, `not_isPositiveMap_sec6PaperExampleMap`, `not_isKadisonSchwarz_sec6PaperExampleMap`, `not_isEntanglementWitness_choiWitness_sec6PaperExampleMap`, `mtrace_choiWitness_unital_eq_one`, `mtrace_choiWitness_sec6PaperExampleMap_eq_one` | $\lambda = 1, k = 3/5$ (`sec6PaperExampleMap`) vs. $\lambda = 1/2, k = 1/2$ (`nonTPKSWitnessMap`) | Proves $(\lambda, k) = (1, 3/5)$ fails positivity, KS, and `IsEntanglementWitness (choiWitness sec6PaperExampleMap)` and has $\mathrm{Tr}(W_\Phi) = 1$ (reported eigenvalues correspond to $2 W_\Phi$), while certifying $(\lambda, k) = (1/2, 1/2)$ as a genuine non-TP unital KS entanglement witness | `choiWitness`, `IsEntanglementWitness`, `IsTracePreserving` | Repairs parameter choice using Example 3 while proving all $(\lambda, k) = (1, 3/5)$ counterexamples (`## Formalization Notes` §6) | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
