# A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying Property (E. A)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of G. V. R. Babu and Alemayehu G. Negash (`arXiv:2508.00839v1`).

## Formalization Notes

All notes below refer to the compiled source `AMEN__090818__Final_version.tex` (`arXiv:2508.00839v1`, published in *Applied Mathematics E-Notes*, 10 (2010), 167–174).

1. **Theorem 1.5 (`AMEN__090818__Final_version.tex`, lines 116–124, `arXiv:2508.00839v1`) — Omission of the word "common" in the conclusion**:
   - **Source text**: Line 112 introduces Theorem 1.5 (citing Beg and Abbas, *Fixed Point Theory and Applications*, 2008, Art. ID 74503, Theorem 2.5) as an "existence theorem of common fixed points of a pair of selfmaps", while line 124 writes "then $f$ and $T$ have a unique fixed point in $X$" (compare Theorem 2.1, line 159: "have a unique common fixed point in $X$").
   - **Discrepancy & counterexample**: Taken literally as asserting that $f$ itself has a unique fixed point in $X$, the conclusion does not hold. On the complete metric space $X = [0, \infty)$ (`NNReal`), the identity map $f = \mathrm{id}_X$, the constant map $T(x) = 0$, and the strictly increasing coercive control function $\varphi(t) = \frac{1}{2} t \in \Phi$ satisfy every hypothesis of Theorem 1.5 (weak compatibility, $\lim_{t \to \infty} \varphi(t) = \infty$, weak contractivity, $T(X) = \{0\} \subseteq X = f(X)$, and completeness of $f(X)$), and $0$ is the unique *common* fixed point of $f$ and $T$, whereas every point of $[0, \infty)$ (in particular both $0$ and $1$) is a fixed point of $f$.
   - **Lean declarations**: Counterexample to per-map uniqueness in `Papers.arxiv_2508_00839.not_existsUnique_fixedPt_beg_abbas_left` (`Papers/arxiv_2508_00839/BegAbbas.lean`); unique common fixed point theorem in `Papers.arxiv_2508_00839.existsUnique_commonFixedPt_beg_abbas` (`Papers/arxiv_2508_00839/BegAbbas.lean`).

2. **Example 3.4 (`AMEN__090818__Final_version.tex`, lines 420–422, `arXiv:2508.00839v1`) — Numerical value of the asymptotic commutator distance**:
   - **Source text**: For $X = [\frac{1}{2}, 1]$, $f(x) = 1$ on $[\frac{1}{2}, \frac{2}{3})$ and $f(x) = x$ on $[\frac{2}{3}, 1]$, $T(x) = \frac{1}{2}$ on $[\frac{1}{2}, \frac{2}{3})$ and $T(x) = 1 - \frac{1}{2}x$ on $[\frac{2}{3}, 1]$, and $x_n = \frac{2}{3} + \frac{1}{n}$ ($n \ge 4$), lines 420–422 state that "$(f, T)$ is not compatible, for $\lim_{n \to \infty} d(fTx_n, Tfx_n) = \frac{1}{6} \neq 0$."
   - **Note**: For every $n \ge 4$, $T(x_n) = \frac{2}{3} - \frac{1}{2n} \in [\frac{1}{2}, \frac{2}{3})$, so $f(T(x_n)) = 1$, while $f(x_n) = \frac{2}{3} + \frac{1}{n} \in [\frac{2}{3}, 1]$ gives $T(f(x_n)) = \frac{2}{3} - \frac{1}{2n}$. Consequently $d(fTx_n, Tfx_n) = \frac{1}{3} + \frac{1}{2n}$, whose limit as $n \to \infty$ is $\frac{1}{3}$ rather than $\frac{1}{6}$. Because $\frac{1}{3} \neq 0$, the qualitative conclusion that $(f, T)$ is noncompatible holds as stated.
   - **Lean declarations**: Exact limit $\frac{1}{3}$ and refutation of $\frac{1}{6}$ in `Papers.arxiv_2508_00839.tendsto_dist_comm_closedUnitHalfSeq` and `Papers.arxiv_2508_00839.not_tendsto_dist_comm_closedUnitHalfSeq_one_sixth`, together with noncompatibility in `Papers.arxiv_2508_00839.isNoncompatiblePair_closedUnitHalf` and `Papers.arxiv_2508_00839.not_metricCompatible_closedUnitHalf` (`Papers/arxiv_2508_00839/Examples.lean`).

3. **Remark 3.8 (`AMEN__090818__Final_version.tex`, lines 505–507, `arXiv:2508.00839v1`) — Cross-reference to Theorem 2.1 instead of Theorem 3.1**:
   - **Source text**: Remark 3.8 writes "If we delete the condition '$f(X)$ is closed' from Theorem 2.1, then the maps $f$ and $T$ may have no common fixed points, which is shown by the following example [Example 3.9]."
   - **Note**: Theorem 2.1 assumes $T(X) \subseteq f(X)$ and completeness of $f(X)$ rather than property (E. A) and closedness of $f(X)$ (and any complete subspace of a metric space is automatically closed). In Example 3.9, $T(X) = [\frac{1}{2}, \frac{2}{3}) \not\subseteq (\frac{2}{3}, 1] = f(X)$, and Example 3.9 instead verifies property (E. A), weak compatibility, and relative weak contractivity while $f(X) = (\frac{2}{3}, 1]$ fails to be closed — isolating the closed-range hypothesis of **Theorem 3.1** (parallel to Remark 3.10 for property (E. A) in Theorem 3.1).
   - **Lean declarations**: Verification that Example 3.9 fails $T(X) \subseteq f(X)$ and isolates closedness of $f(X)$ in Theorem 3.1 in `Papers.arxiv_2508_00839.not_range_openRangeSharpT_subset`, `Papers.arxiv_2508_00839.not_isClosed_range_openRangeSharpF`, `Papers.arxiv_2508_00839.not_exists_commonFixedPt_openRangeSharp`, and `Papers.arxiv_2508_00839.exists_hasPropertyEA_not_isClosed_no_commonFixedPt` (`Papers/arxiv_2508_00839/Sharpness.lean`), alongside a separate completeness-sharpness witness satisfying $T(X) \subseteq f(X)$ for Theorem 2.1 in `Papers.arxiv_2508_00839.sharpness_isComplete_range` (`Papers/arxiv_2508_00839/BegAbbas.lean`).

## Source & Attribution

- **Title**: A Common Fixed Point Theorem For Weakly Compatible Mappings Satisfying Property (E. A)
- **Authors**: G. V. R. Babu and Alemayehu G. Negash (appearing as G. N. Alemayehu in the article header)
- **Copyright**: Copyright © 2010, 2025 G. V. R. Babu and Alemayehu G. Negash, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2508.00839 (`arXiv:2508.00839v1`); published in *Applied Mathematics E-Notes*, 10 (2010), 167–174.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2508_00839.lean` and `Papers/arxiv_2508_00839/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2508.00839v1`, translating its definitions, theorems, proofs, and examples into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, remarks, theorems, corollaries, and concrete examples of `arXiv:2508.00839v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems or unproved conjecture hypotheses are assumed. In Theorem 1.5 and Theorem 2.1, where existence of an initial orbit point $x_0 \in X$ is used without an assumed sequence, the standard convention that the metric space $(X, d)$ is nonempty is stated explicitly via `[Nonempty X]`.

### Key Results Formalized

1. **Compatibility, Noncompatibility, Property (E. A), and Weak Compatibility (Section 1)**:
   - Jungck compatibility (`Function.MetricCompatible`), noncompatibility (`Metric.IsNoncompatiblePair`, including its equivalence with nonzero or nonexistent asymptotic commutator distance), Aamri–El Moutawakil property (E. A) (`Topology.HasPropertyEA`), and Jungck–Rhoades weak compatibility (`Function.WeaklyCompatible`).
   - Proof that noncompatibility implies property (E. A) while the converse fails on $[0, 1)$ (Remark 1.2 and Example 1.3), mutual independence of weak compatibility and property (E. A) (Remark 1.4(i)), and proof that compatibility implies weak compatibility while the converse fails (Remark 1.4(ii)).
2. **Modified Beg–Abbas Common Fixed Point Theorem (Section 2)**:
   - Proof of Theorem 2.1 (`Papers.arxiv_2508_00839.existsUnique_commonFixedPt_of_range_subset_isComplete`), establishing existence and uniqueness of a common fixed point for weakly compatible self-maps $f, T \colon X \to X$ when $T$ is weakly contractive with respect to $f$, $T(X) \subseteq f(X)$, and $f(X)$ is complete, dropping monotonicity and coercivity ($\lim_{t \to \infty} \varphi(t) = \infty$) from Beg and Abbas's Theorem 1.5 (`Papers.arxiv_2508_00839.existsUnique_commonFixedPt_beg_abbas`).
   - Verification of Example 2.2 on $[0, \infty)$ (`NNReal`) with a non-monotone control function $\varphi \in \Phi$ satisfying $\lim_{t \to \infty} \varphi(t) = 0$.
3. **Common Fixed Points Under Property (E. A) and Closed Range (Section 3)**:
   - Proof of Theorem 3.1 (`Papers.arxiv_2508_00839.existsUnique_commonFixedPt_of_hasPropertyEA_isClosed`), establishing existence and uniqueness of a common fixed point for weakly compatible self-maps satisfying property (E. A), weak contractivity of $T$ with respect to $f$, and closedness of $f(X)$, without requiring $T(X) \subseteq f(X)$ or completeness.
   - Corollaries for noncompatible pairs (Corollary 3.2), Boyd–Wong relative contractions (Corollary 3.3), and closed subsets with asymptotically coinciding orbits (Corollary 3.6).
   - Verification of the infinite-dimensional nonnegative bounded sequence space model $\ell_\infty^+$ (`Papers.arxiv_2508_00839.NonnegLinfty`, Example 3.5), showing that $T(\{x_n\}) = \{x_n / (1 + x_n)\}$ satisfies all hypotheses of Theorem 3.1 with unique common fixed point $0$ while failing to be a Banach contraction for any constant $k \in (0, 1)$, alongside all interval examples and sharpness counterexamples (Examples 3.4, 3.7, 3.9, and 3.11; Remarks 3.8 and 3.10).

## Module Layout

| Paper Section (`arXiv:2508.00839v1`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (Definitions 1.1 & 1.6, $\Phi$, Boyd–Wong) | `PaperLib.Topology.FixedPoint.PropertyEA` | Reusable definitions and basic theory of coincidence/common fixed points, compatibility, noncompatibility, property (E. A), weak compatibility, control class $\Phi$, and relative weak and Boyd–Wong contractions |
| Section 1 (Remark 1.2, Example 1.3, Remark 1.4) | `Papers.arxiv_2508_00839.Compatibility` | Half-open interval model $[0, 1)$ separating property (E. A) from noncompatibility, independence witnesses for weak compatibility vs. property (E. A), and separation of weak compatibility from compatibility |
| Sections 1–2 (Theorem 1.5, Theorem 2.1, Example 2.2) | `Papers.arxiv_2508_00839.BegAbbas` | Jungck orbit Cauchy estimates, Theorem 2.1, Beg–Abbas Theorem 1.5, non-monotone control model on $[0, \infty)$, and completeness sharpness on $(0, 1]$ |
| Section 3 (Theorem 3.1, Corollaries 3.2, 3.3, 3.6, Example 3.5) | `Papers.arxiv_2508_00839.MainResult` | Main common fixed point theorem under property (E. A), noncompatible and Boyd–Wong corollaries, closed-subset fixed point corollary, and infinite-dimensional $\ell_\infty^+$ model |
| Section 3 (Examples 3.4 & 3.7) | `Papers.arxiv_2508_00839.Examples` | Supporting interval models on $[1/2, 1]$ and $\{0\} \cup [1/3, 1]$ |
| Section 3 (Remarks 3.8 & 3.10; Examples 3.9 & 3.11) | `Papers.arxiv_2508_00839.Sharpness` | Sharpness counterexamples on $[1/2, 1]$ for closedness of $f(X)$ and property (E. A) |
| Umbrella | `Papers.arxiv_2508_00839` | Top-level re-export of all paper modules |
