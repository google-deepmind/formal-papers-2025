# A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takuma Byakuno's preprint *A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff space* (`arXiv:2507.07449v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source document: `CP_GHBs2GHBs.tex` (`arXiv:2507.07449v2`, Takuma Byakuno, *A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff space*).

### 1. Closure hypothesis in the Section 3 Remark (`CP_GHBs2GHBs.tex`, lines 355–357)

- **Source statement**: Let $\mathcal{X} \subseteq \mathcal{M}$ be a subset such that $\bigsqcup_{0 \le \lambda \le \omega + 1} X_\lambda \in \mathcal{M}$ for all $X_1, X_2, \dots \in \mathcal{X}$ (with $X_0 = X_\omega = X_{\omega+1} = \mathbf{1}$). Putting $\mathcal{X}_r = \{X \in \mathcal{X} \mid \mathrm{diam}(X) \le r\}$, the remark asserts that $\prod_{n=1}^\infty \mathcal{X}_{r_n}$ can be isometrically embedded into $\mathcal{X}$.
- **Note**: Requiring only $\mathfrak{S}_r(X) \in \mathcal{M}$ imposes no closure condition on $\mathcal{X}$, because $\mathfrak{S}_r(X)$ is always a compact metric space in $\mathcal{M}$ whenever $\mathrm{diam}(X_n) \le r_n$. For any countable subset $\mathcal{X} \subseteq \mathcal{M}$ containing $\mathbf{1}$ and at least one nonempty space in each $\mathcal{B}_{\le r_n}$ of positive diameter, $\prod_{n=1}^\infty \mathcal{X}_{r_n}$ is uncountable and therefore cannot even inject into $\mathcal{X}$.
- **Counterexample (`Applications.lean`)**: `erratum_remark_counterexample_countable_set` takes $r_n = (1/2)^{n+1}$ (`halfPowSeq`) and the countable set `erratumRemarkSet` $= \{\mathbf{1}\} \cup \{ (1/2)^{n+2}\mathbbm{2} \mid n \in \mathbb{N} \} \subseteq \mathcal{M}$, verifies both `Countable erratumRemarkSet` and `∀ X, sumMap X ∈ univ`, and proves `¬ ∃ f : ProdGHSubBall halfPowSeq_pos halfPowSeq_summable erratumRemarkSet → erratumRemarkSet, Isometry f` by injecting `ℕ → Bool`.
- **Amended statement (`Applications.lean`)**: Requiring $\mathfrak{S}_r(X) \in \mathcal{X}$ for all $X \in \prod_{n=0}^\infty \mathcal{X}_{r_n}$ yields the stated isometric embedding into $\mathcal{X}$ (`isometry_sumMap_subtype_of_closed` and `isometry_sumMap_subtypeSphere_of_closed`), which applies directly to the Hausdorff-dimension level sets $\mathcal{W}_a$ (`sumMap_mem_ghHausdorffLevel`, `isometry_sumMap_ghHausdorffLevel`).

### 2. Diameter bound in the proof of Corollary 1.4 (`CP_GHBs2GHBs.tex`, lines 373–378)

- **Source proof**: Defining $\mathbbm{2} = \{-1, 1\} \subseteq \mathbb{R}$, the proof asserts that $x_n \mapsto x_n \mathbbm{2}$ isometrically embeds $\{(x_n)_{n=1}^\infty \in \ell^\infty \mid 0 \le x_n \le r_n\}$ into $\prod_{n=1}^\infty \mathcal{B}_{\le r_n}$ and hence into $\mathcal{B}_{36c - 3r_1} \subseteq \mathcal{M}$ via Theorem 1.3.
- **Note**: Since $\mathrm{diam}(\mathbbm{2}) = |1 - (-1)| = 2$, we have $\mathrm{diam}(x_n \mathbbm{2}) = 2 x_n$ for $x_n > 0$ (and at $x_n = 0$ one uses the one-point space $\mathbf{1}$ rather than scaling by $t > 0$). Whenever $x_n > r_n / 2$, $x_n \mathbbm{2} \notin \mathcal{B}_{\le r_n}$; in particular, $r_n \mathbbm{2}$ has diameter $2r_n > r_n$. Moreover, because $d_{\mathrm{GH}}(X, Y) \le \frac{1}{2}\max\{\mathrm{diam}(X), \mathrm{diam}(Y)\}$, the ball $\mathcal{B}_{\le t}$ has diameter at most $t / 2 < t$ for every $t > 0$, so $[0, t]$ admits no isometric embedding into $\mathcal{B}_{\le t}$.
- **Counterexamples (`Applications.lean`)**:
  - `erratum_cor_1_4_scaledTwo_not_mem_ghBall`: for every $t > 0$, `scaledTwo t ∉ ghBall t` because `ghDiam (scaledTwo t) = 2 * t`.
  - `erratum_cor_1_4_no_isometry_Icc_to_ghBall`: for every $t > 0$, `¬ ∃ f : Set.Icc (0 : ℝ) t → ghBall t, Isometry f`.
- **Amended proof (`Applications.lean`)**: The statement of Corollary 1.4 itself holds as written: mapping $x_n = 0$ to $\mathbf{1}$ and $x_n > 0$ to $x_n \mathbbm{2}$ (`scaledTwo (x n)`) embeds $\{(x_n) \mid 0 \le x_n \le r_n\}$ isometrically into $\prod_{n=0}^\infty \mathcal{B}_{\le 2 r_n}$ (`isometry_ellInftyBoxToProdGHBall`) and, by Theorem 1.3 applied to $(2 r_n)$, into $\mathcal{B}_{72c - 6r_1} \subseteq \mathcal{M}$ (`ellInftyBoxEmbed`, `isometry_ellInftyBoxEmbed`, `ellInftyBoxEmbed_mem_ghSphere` into `ghSphere (72 * (∑' n, r n) - 6 * r 0)`, `exists_isometry_ellInftyBox_to_GHSpace`).

### Note on Minor Proof Typos Handled Directly

In the Section 3 proof of Theorem 1.3 (`CP_GHBs2GHBs.tex`), the case ruling out $y_0 \in Y_{\omega+1}, y_{\omega+1} \in Y_0$ (lines 294–309) omits the subcase $y_\omega \in Y_{\omega+1}$ (resolved in `IsometricEmbedding.lean` via $|d_X(p_0, p_\omega) - d_Y(y_0, y_\omega)| < 2c$, since $d_Y(y_0, y_\omega) = 0$ while $d_X(p_0, p_\omega) = 12c - 3r_1 \ge 9c$), and has minor notation slips ($p_0$ for $p_\omega$/$p_{\omega+1}$ at line 246, $< \omega+1$ vs $\le \omega+1$ at line 289, $y_0$ for $y_\omega$ at line 300, $<$ vs $\le$ at line 305, $\mathrm{diam}(R)$ for $\mathrm{dis}(R)$ and $>$ vs $\ge$ at line 315). None of these affect the truth of Theorem 1.3.

## Source & Attribution

- **Title**: *A sequence of compact metric spaces and an isometric embedding into the Gromov-Hausdorff space*
- **Author(s)**: Takuma Byakuno
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.07449v2 (`arXiv:2507.07449v2`); arXiv math.MG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: All numbered results in `CP_GHBs2GHBs.tex` (`arXiv:2507.07449v2`)—Section 1 scaling/diameter identities and Proposition 1.2, Theorem 1.3, Corollary 1.4, Section 2 Gromov–Hausdorff distance properties and ordinal sums, and Section 3's ordinal sum space $\mathfrak{S}_r(X)$, isometric embedding proof, and Remark on Hausdorff-dimension level sets $\mathcal{W}_a$—are formalized unconditionally on `GromovHausdorff.GHSpace`, `lp (fun _ : ℕ ↦ ℝ) ⊤`, and `Fin n → ℝ` in `namespace Papers.arxiv_2507_07449`.
- **Indexing convention**: The positive summable sequence $(r_n)$ is indexed over `ℕ` starting at `0` (`r : ℕ → ℝ`), so `r 0` corresponds to $r_1$ in the source preprint and the target diameter sphere is `36 * (∑' n, r n) - 3 * r 0`.
- **Formalization notes handled**: Two mathematical discrepancies in the source preprint (the closure hypothesis in the Remark, and the factor-of-$2$ diameter bound in the proof of Corollary 1.4) are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. In Corollary 1.4, the statement itself holds as written via applying Theorem 1.3 to the doubled sequence `2 * r` (embedding into `ghSphere (72 * (∑' n, r n) - 6 * r 0)`).

## Module Structure

| Source Section / Result | Module | Key Lean Declarations (`Papers.arxiv_2507_07449.*`) |
|:--- |:--- |:--- |
| Section 1 (scaling, $2$-Lipschitzness of $\mathrm{diam}$, $\mathcal{B}_s$, $\mathcal{B}_{\le s}$) | `Papers/arxiv_2507_07449/Preliminaries.lean` | `ScaledSpace`, `diam_scaledSpace`, `ghDiam`, `ghSphere`, `ghBall`, `ghDist_punit_eq_half_diam`, `abs_diam_sub_le_two_mul_ghDist`, `abs_ghDiam_sub_le_two_mul_dist`, `ghDist_scaledSpace`, `ghDist_scaledSpace_self` |
| Section 2 (correspondence distortion, $d_{\mathrm{GH}}$ properties `(1)`–`(4)`, ordinal sums) | `Papers/arxiv_2507_07449/Preliminaries.lean` | `ghDist_le_half_max_diam`, `ghDist_nonneg_le_max_diam`, `ghDist_symm`, `ghDist_triangle`, `ghDist_eq_zero_iff_isometryEquiv`, `SumIndex`, `rPrime`, `finSupSum_eq_tsum`, `cumSum`, `cumSum_strictMono`, `cumSum_gap_ge_three_mul`, `tendsto_cumSum_nat` |
| Section 3 (construction, compactness, and diameter of $\mathfrak{S}_r(X)$) | `Papers/arxiv_2507_07449/SumSpace.lean` | `SumFiber`, `SumSpace`, `instMetricSpaceSumSpace`, `isometry_sumFiberIncl`, `instCompactSpaceSumSpace`, `diam_sumSpace`, `ghDiam_toGHSpace_sumSpace`, `toGHSpace_sumSpace_mem_ghSphere` |
| Theorem 1.3 & Section 3 proof | `Papers/arxiv_2507_07449/IsometricEmbedding.lean` | `ProdGHBall`, `instMetricSpaceProdGHBall`, `exists_nat_dist_eq_dist`, `sumMap`, `sumMapSphere`, `sumMap_mem_ghSphere`, `dist_sumMap_eq`, `isometry_sumMap`, `isometry_sumMapSphere` |
| Section 3 Remark ($\mathcal{W}_a$ and closed subsets) | `Papers/arxiv_2507_07449/Applications.lean` | `ghSubBall`, `ProdGHSubBall`, `isometry_sumMap_subtype_of_closed`, `ghDimH`, `ghHausdorffLevel`, `ghDimH_toGHSpace_sumSpace`, `sumMap_mem_ghHausdorffLevel`, `isometry_sumMap_ghHausdorffLevel` |
| Corollary 1.4 | `Papers/arxiv_2507_07449/Applications.lean` | `twoPtSet`, `scaledTwo`, `ghDiam_scaledTwo`, `dist_scaledTwo`, `ellInftyBox`, `ellInftyBoxEmbed`, `isometry_ellInftyBoxEmbed`, `ellInftyBoxEmbed_mem_ghSphere`, `exists_isometry_ellInftyBox_to_GHSpace` |
| Proposition 1.2 | `Papers/arxiv_2507_07449/Applications.lean` | `exists_isometry_bounded_fin_fun_to_GHSpace` |
| Formalization notes counterexamples & witnesses | `Papers/arxiv_2507_07449/Applications.lean` | `erratum_cor_1_4_scaledTwo_not_mem_ghBall`, `erratum_cor_1_4_no_isometry_Icc_to_ghBall`, `erratum_remark_counterexample_countable_set`, `dist_sumMap_witnessProdGHBall`, `ghDiam_witnessHausdorffOne`, `ghDimH_witnessHausdorffOne` |
| Umbrella export | `Papers/arxiv_2507_07449.lean` | Re-exports all four modules |
