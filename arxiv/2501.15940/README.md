# Equivalent Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chang Sun and Zhenghe Zhang, *"Equivalent Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences"* (`arXiv:2501.15940`, DOI `10.3934/dcds.2025128`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2501.15940`, Chang Sun & Zhenghe Zhang, *"Equivalent Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences"*).

None of the six items below affects the validity of the paper's three main theorems—Theorem 1 (`hasDominatedSplitting_iff_svg_fi`), Theorem 3 (`cocycleHasDominatedSplitting_iff_svg_fi`), and Theorem 2 (`avalanche_principle_singular`)—or the conclusions of Example 1. Each item concerns an intermediate statement, display estimate, or remark and is accompanied by a formally verified Lean 4 counterexample (and, where applicable, an amended theorem).

---

### 1. Singular Value Decomposition Smoothness on Rank-1 Matrices

- **Source location**: Section 2, Lemma 1 (`main.tex`, L368–405).
- **Statement in source**: Claims that for suitable choices of columns of $V(A)$, all three maps $U, V, \Lambda : \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D} \to \mathrm{M}(2, \mathbb{C})$ are $C^\infty$ as maps of real manifolds.
- **Note**: The non-degenerate locus $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$ includes nonzero rank-1 matrices such as $A_0 = \operatorname{diag}(1, 0)$ (where $\sigma_1(A_0) = 1 > 0 = \sigma_2(A_0)$).
  1. Near $A_0 = \operatorname{diag}(1, 0)$, along the real line $t \mapsto \operatorname{diag}(1, t)$ for $|t| \le 1$, we have $\sigma_2(\operatorname{diag}(1, t)) = |t|$, which is not differentiable at $t = 0$. Consequently, neither $\sigma_2$ nor $\Lambda(A) = \operatorname{diag}(\sigma_1(A), \sigma_2(A))$ is differentiable at $A_0$.
  2. Furthermore, no continuous (hence no $C^\infty$) local SVD factorization $A = U(A) \Lambda(A) V(A)^*$ with $U(A), V(A) \in \mathrm{U}(2)$ exists on any open neighborhood of $A_0$: approaching $A_0$ along $\operatorname{diag}(1, r e^{i\theta})$ as $r \to 0^+$ forces $U_{11}(r e^{i\theta}) \overline{V_{11}(r e^{i\theta})} = e^{i\theta}$, contradicting continuity of $U$ and $V$ at $r = 0$. (In the source proof at L401, the normalization $\det(U) = \det(A)/|\det(A)|$ also requires $\det(A) \neq 0$, and the $C^\infty$ frame $V$ exists locally near each matrix rather than necessarily globally without passing to projective/orthogonal-projection form.)
- **Formal counterexamples** (`Papers/arxiv-2501.15940/SvdSmoothness.lean`):
  - `not_isDegenerate_diag_one_zero` confirms $\operatorname{diag}(1, 0) \in \mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$.
  - `not_differentiableAt_sigma2_diag_one_zero` and `not_differentiableAt_svdDiag_diag_one_zero` prove $\sigma_2$ and $\Lambda$ are not real-differentiable at $\operatorname{diag}(1, 0)$.
  - `not_exists_continuous_svd_near_diag_one_zero` proves that no open neighborhood of $\operatorname{diag}(1, 0)$ admits continuous unitary maps $U, V$ with $A = U(A) \Lambda(A) V(A)^*$.
- **Amended statements** (`Papers/arxiv-2501.15940/SvdSmoothness.lean` & `SingularDirections.lean`):
  - On the full non-degenerate set $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$: $\sigma_1$, $\sigma_1^2$, $\sigma_2^2$, the rank-1 orthogonal projections `sProj` and `uProj`, and local affine charts for $s(A)$ and $u(A)$ are $C^\infty$ (`contDiffOn_sigma1`, `contDiffOn_sigma2_sq`, `contDiffOn_sProj`, `contDiffOn_uProj`, `exists_contDiffAt_sDir_cp1Affine`, `exists_contDiffAt_uDir_cp1Affine`, `exists_local_contDiff_svd_V`), while $\Lambda$ is continuous (`continuous_svdDiag`) and $s, u$ are continuous (`continuousOn_sDir`, `continuousOn_uDir`).
  - On the invertible non-degenerate locus $\mathrm{GL}(2, \mathbb{C}) \setminus \mathscr{D}$: $\sigma_2$, $\Lambda$, and local unitary SVD frames $U, V$ are $C^\infty$ (`contDiffOn_sigma2_gl`, `contDiffOn_svdDiag_gl`, `exists_local_contDiff_svd_gl`).
  - Downstream uses in Section 4 (`SeparationAndMain`, `CocycleDomination`) only require continuity of $s$ and $u$ on $\mathrm{M}(2, \mathbb{C}) \setminus \mathscr{D}$, which holds unconditionally.

---

### 2. Factor of $1/2$ and Rank-1 Strict Inequality in Display (36) and Lemma 12

- **Source location**: Section 5, display (36) (`main.tex`, L1019–1021) and Lemma 12, display (39) (`main.tex`, L1024–1058).
- **Statement in source**: With the metric normalized as $d(z, w) = 2 |\det(\vec{z}, \vec{w})| \in [0, 2]$ (Section 2, (10)), display (36) writes $|c_1| = |\det(\vec{v}_2, \vec{u}_1)| = d(s(E_2), u(E_1))$, omitting the factor $1/2$. This carries into (39):
  $$\left|\frac{\sigma_1(E_2 E_1)}{\sigma_1(E_2)\sigma_1(E_1)} - d(s(E_2), u(E_1))\right| < C \max\left\{\frac{\sigma_2(E_2)}{\sigma_1(E_2)}, \frac{\sigma_2(E_1)}{\sigma_1(E_1)}\right\}.$$
  In addition, when both $E_1$ and $E_2$ have rank $1$, the right-hand side vanishes, so strict inequality `$<$` cannot hold even after restoring the factor $1/2$.
- **Note**:
  1. Since $d(s(E_2), u(E_1)) = 2 |\det(\vec{v}_2, \vec{u}_1)|$, the exact overlap identity is $|c_1| = \frac{1}{2} d(s(E_2), u(E_1))$. For $E_1 = E_2 = \operatorname{diag}(1, \delta)$ with small $\delta > 0$, $E_1, E_2 \in \mathrm{GL}(2, \mathbb{C})$ satisfy (37) for arbitrarily large $C_0$, yet $\frac{\sigma_1(E_2 E_1)}{\sigma_1(E_2)\sigma_1(E_1)} = 1$ while $d(s(E_2), u(E_1)) = d(\infty, 0) = 2$, so the left-hand side of (39) equals $1$ whereas the right-hand side is $C \delta \to 0$.
  2. For $E_1 = E_2 = \operatorname{diag}(1, 0)$, (37) holds ($1 > 0$), while both sides of the $1/2$-corrected (39) are $0$, so strict `<` fails.
- **Formal counterexamples** (`Papers/arxiv-2501.15940/AvalancheEstimates.lean`):
  - `erratum2_anglenorm2_counterexample_gl` constructs invertible non-degenerate $E_1, E_2 \in \mathrm{GL}(2, \mathbb{C})$ violating (39) for every $C > 0$ and every $C_0 > 0$.
  - `erratum2_anglenorm2_rank1_strict_counterexample` shows strict `<` fails at $E_1 = E_2 = \operatorname{diag}(1, 0)$ even with the $1/2$ factor.
- **Amended statements** (`Papers/arxiv-2501.15940/AvalancheEstimates.lean`):
  - `norm_svd_overlap_entry`: $|(V_2^* U_1)_{00}| = \frac{1}{2} d(s(E_2), u(E_1))$.
  - `norm_to_angle`: under $\sigma_1(E_2 E_1) > 4 \max\{\sigma_1(E_1)\sigma_2(E_2), \sigma_1(E_2)\sigma_2(E_1)\}$, both (38) (with $c = 1/3, C = 1$) and the non-strict $1/2$-corrected (39) (with $C = 2$) hold for all matrices in $\mathrm{M}(2, \mathbb{C})$, including rank-1 matrices.

---

### 3. Strict First Inequalities on Rank-1 Matrices in Lemma 13

- **Source location**: Section 5, Lemma 13, displays (42)–(44) (`main.tex`, L1080–1090).
- **Statement in source**: States strict first inequalities (`<`) in (42), (43), and (44) for general $E_1, E_2 \in \mathrm{M}(2, \mathbb{C})$.
- **Note**: For rank-1 matrices $E_1 = E_2 = \operatorname{diag}(1, 0)$, all hypotheses hold for every $c \in (0, 2]$ and $\mu > 1$ (since $\sigma_2(E_i) = 0$ and $d(s(E_2), u(E_1)) = 2$), while both the left-hand side and the middle expression in all three displays equal $0$, making the first strict `<` false ($0 < 0$).
- **Formal counterexample** (`Papers/arxiv-2501.15940/AvalancheEstimates.lean`):
  - `erratum3_rank1_strict_counterexample` proves that at $E_1 = E_2 = \operatorname{diag}(1, 0)$ all hypotheses hold while strict `<` fails in all three first inequalities for every $C \in \mathbb{R}$.
- **Amended statement** (`Papers/arxiv-2501.15940/AvalancheEstimates.lean`):
  - `norm_direction_control_one` establishes the three inequalities with non-strict first `≤` (explicit constants $16$ and $10$) and strict second `<` (explicit constants $16/c^2$ and $10/c$), valid for all $\mu > 1$ with $16/c \le \mu^{3/4}$ including rank-1 matrices.

---

### 4. Exponential Decay Rate in Lemma 14

- **Source location**: Section 5, Lemma 14, display (46) (`main.tex`, L1138–1145, proof L1168–1173).
- **Statement in source**: Claims that under the hypotheses of Theorem 2 (for large $\mu > 1$), there is a constant $C$ such that for every $j \in \mathbb{Z}$ and every $n \ge 2$,
  $$\frac{\sigma_2(B_n(j))}{\sigma_1(B_n(j))} \le C \mu^{-\frac{n+1}{2}}.$$
- **Note**: In the inductive step at `main.tex` L1170, (42) is cited with $d(s_1(j+k), u_k(j+k))^{-1}$ rather than $d(s_1(j+k), u_k(j+k))^{-2}$. Using the actual exponent $-2$, the per-step multiplicative factor is proportional to $\mu^{-1} \cdot d^{-2} \approx C_0 \mu^{-1/2}$ rather than $\mu^{-3/4}$, and the leading constant accumulates geometrically across $n$. Concretely, for every $\mu > 16$, consider the constant sequence $B(j) \equiv R_\theta \operatorname{diag}(1, \mu^{-1})$ where $R_\theta \in \mathrm{SO}(2)$ has $\cos\theta = \mu^{-1/4}$. This sequence satisfies $\frac{1}{2} < \|B(j)\| = 1 < 2$, (3) ($\sigma_2/\sigma_1 = \mu^{-1}$), and (4) ($\sigma_1(B)^2 / \sigma_1(B^2) \le \mu^{1/4}$). Yet $A = R_\theta \operatorname{diag}(1, \mu^{-1})$ has two real eigenvalues $0 < \lambda_2 < \lambda_1 < \mu^{-1/4}$, so $\|A^n\| \le K \lambda_1^n$ and
  $$\frac{\sigma_2(A^n)}{\sigma_1(A^n)} = \frac{\mu^{-n}}{\|A^n\|^2} \ge K^{-2} \left(\frac{\mu^{-1/2}}{\lambda_1^2}\right)^n \mu^{-n/2},$$
  where $\mu^{-1/2} / \lambda_1^2 > 1$. Hence $\frac{\sigma_2(B_n(0))}{\sigma_1(B_n(0))} / \mu^{-(n+1)/2} \to +\infty$ as $n \to \infty$, violating (46) for every $C \in \mathbb{R}$ and every $\mu > 16$.
- **Formal counterexample** (`Papers/arxiv-2501.15940/AvalancheInduction.lean`):
  - `erratum4_norm_control_counterexample` proves that for every $\mu > 16$, the constant sequence above satisfies all hypotheses of Theorem 2 while violating (46) for every $C \in \mathbb{R}$.
- **Amended statement** (`Papers/arxiv-2501.15940/AvalancheInduction.lean`):
  - `norm_direction_control_n` proves the sharp inductive bounds for all $\mu \ge 2^{24}$, $n \ge 2$, and $j \in \mathbb{Z}$ with decay rate $\mu^{-1/4}$ per step:
    $$\frac{\sigma_2(B_n(j))}{\sigma_1(B_n(j))} \le \mu^{-(n+3)/4}, \qquad d(s_n(j), s_{n-1}(j)) \le 20 \mu^{-(n+1)/4}, \qquad d(u_n(j), u_{n-1}(j)) \le 20 \mu^{-(n+1)/4}.$$
  - This yields the exact telescoping bound $d(u_k(j), u_1(j)) \le 40 \mu^{-3/4}$ (`cp1Dist_uSeq_u1_le`), the separation $d(s_1(j), u_k(j)) > \frac{1}{2} \mu^{-1/4}$ (`cp1Dist_s1_uSeq_gt`), both `(SVG)` and `(FI)` (`avalanche_principle_svg_fi`), and the unmodified Avalanche Principle Theorem 2 with the exact $\mu^{-1/2}$ error term (`avalanche_principle_singular`).

---

### 5. Missing Denominator Factor in Display (6) of Example 1

- **Source location**: Section 1, Example 1, display (6) (`main.tex`, L263–267).
- **Statement in source**: Bounds $\sigma_2(B_n(j))$ for $n \ge 2$ and $j \in \mathbb{Z}$ by replacing $\|B_n(j)\|_{\max} \ge 2^{-\sum_{k=1}^{n-1} |j+k|}(2^{2n} - 1)$ with $2^{2n - \sum_{k=1}^{n-1} |j+k|}$ in the denominator, obtaining $\sigma_2(B_n(j)) \le 2^{-\sum_{k=0}^n |j+k|}$.
- **Note**: Dropping the $-1$ in $2^{2n} - 1$ enlarges the denominator rather than shrinking it. At $n = 2, j = 2$, $B_2(2) = 2^{-3} \begin{pmatrix} 4 & -15 \\ 0 & 2^{-4} \end{pmatrix}$ has Frobenius norm squared $2^{-6}(16 + 225 + 2^{-8}) < 2^{-6} \cdot 256$, so $\sigma_1(B_2(2)) < 2^{-3} \cdot 16 = 2$, while $|\det(B_2(2))| = 2^{-6} \cdot 2^{-2} = 2^{-8}$; thus $\sigma_2(B_2(2)) > 2^{-9} = 2^{-\sum_{k=0}^2 |2+k|}$.
- **Formal counterexample** (`Papers/arxiv-2501.15940/Example.lean`):
  - `sigma2_seqProd_exampleB_literal_counterexample` and `not_forall_sigma2_seqProd_exampleB_literal` prove $\sigma_2(B_2(2)) > 2^{-9}$.
- **Amended statement** (`Papers/arxiv-2501.15940/Example.lean`):
  - `sigma2_seqProd_exampleB_le` proves the exact bound
    $$\sigma_2(B_n(j)) \le \frac{2^{2n}}{2^{2n} - 1} \cdot 2^{-\sum_{k=0}^n |j+k|} \qquad (n \ge 2,\; j \in \mathbb{Z}).$$
  - Since $\frac{2^{2n}}{(2^{2n}-1)(2^{2(n+1)}-1)} < 2^{-2n}$ for all $n \ge 2$, the example's `(SVG)` bound (`exampleB_hasSVGWith` with $(C, \mu) = (1, 4)$), failure of `(FI)` (`exampleB_not_hasFI`), and absence of dominated splitting (`exampleB_not_hasDominatedSplitting`) all hold unmodified.

---

### 6. Hull Remark Following Example 1

- **Source location**: Section 1, Remark 1 (`main.tex`, L306–308; referenced at L193).
- **Statement in source**: States that while Example 1 does not have $E^s \neq E^u$, one can embed the sequence $B$ into its hull $\mathrm{Hull}(B)$ and find a sequence in $\mathrm{Hull}(B)$ satisfying `(SVG)` while $E^s(j) = E^u(j)$.
- **Note**:
  1. For Example 1 itself, $E^u(j) = \mathrm{span}\{(1, 0)^T\} \neq \mathrm{span}\{(1, 2^{-|j|})^T\} = E^s(j)$ at every $j \in \mathbb{Z}$; only uniform separation $\inf_{j \in \mathbb{Z}} d(E^u(j), E^s(j)) > 0$ fails.
  2. In the product topology on $\mathrm{M}(2, \mathbb{C})^{\mathbb{Z}}$, the hull $\mathrm{Hull}(B) = \overline{\{T^m(B) : m \in \mathbb{Z}\}}$ consists exclusively of the integer shifts $T^m(B)$ ($m \in \mathbb{Z}$) together with the single constant nilpotent limit sequence $\omega_\infty(k) \equiv \begin{pmatrix} 0 & -3 \\ 0 & 0 \end{pmatrix}$. Every shift $T^m(B)$ satisfies `(SVG)` and has canonical singular-direction limits $E^u_{T^m(B)}(j) = E^u_B(j + m) \neq E^s_B(j + m) = E^s_{T^m(B)}(j)$ for every $j \in \mathbb{Z}$. On the other hand, the sole non-orbit hull element $\omega_\infty$ satisfies $(\omega_\infty)_2(j) = \omega_\infty(j+1)\omega_\infty(j) = 0$ for all $j \in \mathbb{Z}$, so $\sigma_1((\omega_\infty)_2(j)) = 0$ and `(SVG)` fails for $\omega_\infty$ (Proposition 1 transfers `(SVG)` to the hull only jointly with `(FI)` via Lemma 6). Although the constant section $E(j) \equiv \mathrm{span}\{(1, 0)^T\}$ is $\omega_\infty$-invariant, no sequence in $\mathrm{Hull}(B)$ satisfies both `(SVG)` and $E^u(j) = E^s(j)$.
- **Formal characterization and refutation** (`Papers/arxiv-2501.15940/Example.lean`):
  - `seqHull_exampleB_eq` proves $\mathrm{Hull}(B) = \{T^m(B) : m \in \mathbb{Z}\} \cup \{\omega_\infty\}$.
  - `seqProd_exampleBInfty_two`, `exampleBInfty_not_hasSVG`, and `exampleBInfty_cp1Zero_isBInvariant` prove $(\omega_\infty)_2(j) = 0$, $\neg \mathrm{HasSVG}(\omega_\infty)$, and $\omega_\infty$-invariance of $E(j) \equiv [1 : 0]$.
  - `sLim_exampleB`, `uLim_exampleB`, `uLim_ne_sLim_homeoIter_leftShift_exampleB`, `uLim_ne_sLim_of_mem_seqHull_exampleB_hasSVG`, and `not_exists_mem_seqHull_exampleB_hasSVG_and_uLim_eq_sLim` prove that every sequence $\omega \in \mathrm{Hull}(B)$ satisfying `(SVG)` has $E^u_\omega(j) \neq E^s_\omega(j)$ for all $j \in \mathbb{Z}$, giving a counterexample to Remark 1.
- **Impact**: None on Example 1 or the three main theorems; Example 1 already demonstrates that `(SVG)` alone does not guarantee uniform separation $\inf_j d(E^u(j), E^s(j)) > 0$, `(FI)`, or dominated splitting.

## Source & Attribution

- **Title**: *Equivalent Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences*
- **Author(s)**: Chang Sun, Zhenghe Zhang
- **Copyright**: Copyright © 2025 Chang Sun, Zhenghe Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15940 (`arXiv:2501.15940v1`); DOI: https://doi.org/10.3934/dcds.2025128; *Discrete and Continuous Dynamical Systems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized source**: `main.tex` (`arXiv:2501.15940`, Sections 1–5).
- **Main results**: All three headline theorems of the paper are proved in full without weakening:
  1. **Sequence domination equivalence** (`hasDominatedSplitting_iff_svg_fi`, Theorem 1): a bounded sequence $B : \mathbb{Z} \to \mathrm{M}(2,\mathbb{C})$ has a dominated splitting if and only if it satisfies both singular value gap `(SVG)` and fast invertibility `(FI)`.
  2. **Cocycle domination equivalence** (`cocycleHasDominatedSplitting_iff_svg_fi`, Theorem 3): for a continuous $\mathrm{M}(2,\mathbb{C})$-cocycle $(T, A)$ over a compact topological space $\Omega$, $(T, A)$ has a dominated splitting if and only if it satisfies `(SVG)` and `(FI)`.
  3. **Avalanche Principle for $\mathrm{M}(2,\mathbb{C})$-sequences** (`avalanche_principle_singular` and `avalanche_principle_singular_exists`, Theorem 2): under the uniform norm bounds and singular-value gap / two-step overlap conditions for sufficiently large $\mu > 1$ (explicitly $\mu \ge 2^{24}$), $B$ has a dominated splitting and satisfies the log-norm expansion (5) with explicit universal constant $C = 48$ (with the routine non-degeneracy guard $B(j+1)B(j) \neq 0$ ensuring the ratio in (4) is defined).
- **Refinements in intermediate statements**: Six intermediate statements, display estimates, and remarks in the source manuscript require adjustments (documented with formal Lean counterexamples and amended versions where applicable in `## Formalization Notes`). None of these affects the validity of the three main theorems or the conclusions of Example 1.

## Mathematical Carriers

All declarations live in `namespace Papers.arxiv_2501_15940` and are stated directly on canonical mathematical types:

- Matrices: `Mat2ℂ := Matrix (Fin 2) (Fin 2) ℂ` with the Euclidean $\ell^2$ operator norm `Matrix.Norms.L2Operator`.
- Complex projective line: `CP1 := TauCeti.ComplexProjectiveSpace 1` with its Fubini–Study / chordal metric scaled by $2$, matching $d(z, w) = 2 |\det(\vec{z}, \vec{w})| \in [0, 2]$ on unit representatives.
- Dynamical base spaces: universe-polymorphic `[TopologicalSpace Ω] [CompactSpace Ω]` with homeomorphism `T : Ω ≃ₜ Ω`.

## Section-to-Module Mapping

| Paper Section / Items | Lean Module (`Papers/arxiv-2501.15940/`) | Key Declarations |
|---|---|---|
| Section 1 (Definition 1, (SVG), (FI), (2)) & Section 4.2–4.3 defs | `Defs.lean` | `seqProd`, `IsBoundedSeq`, `HasDominatedSplitting`, `HasSVG`, `HasFI`, `HasSVGAndFI`, `HasStrongFI`, `sSeq`, `uSeq`, `CocycleHasDominatedSplitting`, `CocycleHasSVGAndFI`, `leftShift`, `seqHull` |
| Section 1 (Example 1 & Remark 1) | `Example.lean` | `exampleB`, `exampleB_isBoundedSeq`, `exampleB_hasSVG`, `exampleB_not_hasFI`, `exampleB_not_hasDominatedSplitting`, `sigma2_seqProd_exampleB_le`, `seqHull_exampleB_eq`, `not_exists_mem_seqHull_exampleB_hasSVG_and_uLim_eq_sLim` |
| Section 2 ($\mathbb{C}\mathbb{P}^1$, $d$, orthogonality, matrix action) | `ProjectiveLine.lean` | `cp1Dist`, `cp1Affine`, `cp1Zero`, `cp1Infty`, `cp1Perp`, `LineInvariant`, `matAct` |
| Section 2 ($\sigma_1, \sigma_2$, SVD, continuity, (25)) | `SingularValues.lean` | `sigma1`, `sigma2`, `exists_svd`, `sigma1_inv`, `sigma2_inv`, `continuous_sigma1`, `continuous_sigma2` |
| Section 2 & 4.1 ($\mathscr{D}$, $s(A), u(A)$, Lemma 7) | `SingularDirections.lean` | `IsDegenerate`, `sDir`, `uDir`, `sProj`, `uProj`, `continuousOn_sDir`, `continuousOn_uDir`, `cp1Dist_sDir_le_of_norm_apply_lt` |
| Section 2 (Lemma 1 repaired + rank-1 counterexamples) | `SvdSmoothness.lean` | `contDiffOn_sigma1`, `contDiffOn_sProj`, `contDiffOn_uProj`, `exists_local_contDiff_svd_V`, `exists_local_contDiff_svd_gl`, `not_differentiableAt_sigma2_diag_one_zero`, `not_exists_continuous_svd_near_diag_one_zero` |
| Section 3 ((d)', Lemma 2, `DS → SVG + sFI`) | `DominationToSingular.lean` | `norm_seqProd_pos_of_dominatedSplitting`, `domination_implies_wsvg`, `hasStrongFI_of_dominatedSplitting`, `hasSVGAndFI_of_dominatedSplitting` |
| Section 4.1 (Lemmas 6, 8, Remark 2, Lemma 9) | `InvariantDirections.lean` | `inf_norm_seqProd_pos_of_svg_fi`, `sLim`, `uLim`, `exists_invariant_directions_of_svg`, `sLim_eq_ker_of_det_eq_zero`, `uLim_eq_range_of_det_eq_zero`, `uLim_ne_sLim_of_exists_det_eq_zero` |
| Section 4.2 (Hull, Proposition 1, Lemmas 10, 11) & Section 1 (Theorem 1) | `SeparationAndMain.lean` | `seqHull_isCompact`, `hullShift`, `cocycleHasSVGAndFI_hull_iff`, `continuous_cocycleSLim`, `continuous_cocycleULim`, `exists_pos_le_cp1Dist_uLim_sLim`, `exists_domination_of_svg_fi`, `hasDominatedSplitting_iff_svg_fi` |
| Section 4.3 (Proposition 2, Theorem 3) | `CocycleDomination.lean` | `cocycle_continuous_iff_sep`, `cocycleOrbit_hasDominatedSplitting_of_cocycle`, `cocycleHasDominatedSplitting_iff_svg_fi` |
| Section 5 ((36), Lemma 12, Corollary 1, Lemma 13) | `AvalancheEstimates.lean` | `norm_svd_overlap_entry`, `norm_to_angle`, `cor_norm_to_angle`, `norm_direction_control_one`, `erratum2_anglenorm2_counterexample_gl`, `erratum3_rank1_strict_counterexample` |
| Section 5 (Lemma 14 repaired + counterexample, (5) expansion) | `AvalancheInduction.lean` | `norm_direction_control_n`, `erratum4_norm_control_counterexample`, `avalanche_principle_svg_fi`, `avalanche_principle_log_bound` |
| Section 1 & 5 (Theorem 2 + non-vacuity checks) | `AvalanchePrinciple.lean` | `avalanche_principle_singular`, `avalanche_principle_singular_exists`, `nonvacuity_ap_invertible`, `nonvacuity_ap_singular_and_cocycle` |
| Root re-export | `../arxiv-2501.15940.lean` | Imports all submodules above |
