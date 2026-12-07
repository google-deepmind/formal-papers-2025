# Shadowing with Small Diameter Sets of Bounded Cardinality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan Meddaugh and Elyssa Stephens, *"Shadowing with small diameter sets of bounded cardinality"* (`arXiv:2509.04312v1`).

## Source & Attribution

- **Title**: *Shadowing with small diameter sets of bounded cardinality*
- **Authors**: Jonathan Meddaugh and Elyssa Stephens (Department of Mathematics, Baylor University)
- **Source**: https://arxiv.org/abs/2509.04312 (`arXiv:2509.04312v1`, submitted 2025-09-04; staged TeX source `ShadowingBySmallSetsOfBoundedCardinality.tex`)
- **Copyright**: Copyright © 2025 Jonathan Meddaugh and Elyssa Stephens, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under the disclaimer of warranties and limitation of liability in Section 5 of CC BY 4.0 (`provided without warranties`).
- **Modifications**: These Lean 4 modules (`Papers/arxiv_2509_04312.lean` and `Papers/arxiv_2509_04312/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the `arXiv:2509.04312v1` preprint.
- **Non-Endorsement**: No endorsement by the original authors or their institutions is implied.

## Formalization Notes

All definitions, examples, lemmas, propositions, and theorems in `arXiv:2509.04312v1` (`ShadowingBySmallSetsOfBoundedCardinality.tex`) are formalized with two minor statement repairs and several proof-level typographical adjustments:

1. **Full-shift cylinder metric formula (`ShadowingBySmallSetsOfBoundedCardinality.tex:200`, `arXiv:2509.04312v1`)**:
   - The displayed equation on line 200 prints $d(x, y) = \inf\{2^{-i} : x_{[-i,i]} \neq y_{[-i,i]}\}$. For any distinct configurations $x \neq y$ in $\mathcal{A}^{\mathbb{Z}}$, once $x_{[-i_0, i_0]} \neq y_{[-i_0, i_0]}$ at some index $i_0$, one has $x_{[-i, i]} \neq y_{[-i, i]}$ for all $i \ge i_0$, so the infimum of $\{2^{-i} : x_{[-i,i]} \neq y_{[-i,i]}\}$ equals $0$ rather than defining a metric.
   - **Lean counterexample**: `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.sInf_two_inv_pow_ne_eq_zero_bool` proves on `ℤ → Bool` that for $x = (\mathrm{false})_{k \in \mathbb{Z}}$ and $y = (\mathrm{true})_{k \in \mathbb{Z}}$, $x \neq y$ while $\inf\{2^{-i} : \exists k \in [-i, i],\; x_k \neq y_k\} = 0$.
   - **Repaired formalization**: `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.symmetricShiftMetricSpace` instantiates the canonical symmetric cylinder metric `SymbolicDynamics.FullShift.Exhaustion.intStandard.cantorMetricSpace` (`PaperLib.Dynamics.SymbolicDynamics.CantorMetric`), and `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.symmetricShiftDist_eq_sSup` proves $d(x, y) = \sup(\{0\} \cup \{2^{-i} : \exists k \in [-i, i],\; x_k \neq y_k\})$. Moreover, `Subshift.IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric` and `Subshift.HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two_of_metric` show that neighborhood $2$-shadowing holds for every compatible `MetricSpace` on $X$.
2. **SFT word-overlap characterization (`ShadowingBySmallSetsOfBoundedCardinality.tex:331`, `arXiv:2509.04312v1`)**:
   - In the prose recall immediately preceding Definition 3.5 on line 331, the variables $v$ and $w$ are transposed ($uv, vw \in \mathcal{B}(X)$ with $w \in \mathcal{B}_n(X)$ and $n \ge M \implies uvw \in \mathcal{B}(X)$), placing the length bound $n \ge M$ on the suffix $w$ rather than the overlapping middle word (contrast Definition 3.5 on line 334, where $w \in \mathcal{B}_n(X)$ is the middle word).
   - **Lean counterexamples**: `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_exists_suffix_overlap_no101SubshiftZ` and `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.not_exists_suffix_overlap_no101SubshiftNat` prove on the nonempty nontrivial $2$-step binary SFTs `no101SubshiftZ` and `no101SubshiftNat` forbidding `101` that no $M > 0$ satisfies $uv, vw \in \mathcal{B}(X) \implies uvw \in \mathcal{B}(X)$ for all $w \in \mathcal{B}_n(X)$ with $n \ge M$ ($u = 1$, $v = 0$, $w = 10^{M-1}$).
   - **Repaired formalization**: `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.isOfFiniteType_iff_exists_overlapZ` and `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift.Subshift.isOfFiniteType_iff_exists_overlapNat` formalize the exact Lind–Marcus equivalence ($uw, wv \in \mathcal{B}(X) \implies uwv \in \mathcal{B}(X)$ for $w \in \mathcal{B}_n(X)$, $n \ge M$).
3. **Minor proof-level typographical notes (theorem statements unchanged)**:
   - **Example 3.6** (`ShadowingBySmallSetsOfBoundedCardinality.tex:352–355`): $w'_i$ is printed in place of $z'_i$ in the piecewise definition of $z_i$ (`SoficExamples.lean`).
   - **Theorems 3.2 and 3.7** (`ShadowingBySmallSetsOfBoundedCardinality.tex:285,377,389,392,394,396`): $R_i = (6j-2)N$ stands for $R_j = (6j-2)N$; on line 389, $c_{[L_{j+1}-N, L_j]}$ before $c_{(L_{j+1}, L_j-N)}$ stands for $c_{[L_{j+1}-N, L_{j+1}]}$; and on lines 392, 394, 396, the bridge words $w_j, u_j \in \mathcal{B}_{N+1}(X)$ (using $N + 1 > M$) overwrite boundary indices so agreement holds on the open intervals $(N + R_j, R_{j+1})$, $(L_{j+1}, L_j - N)$, $(N + T_j, T_{j+1})$, and $(S_{j+1}, S_j - N)$ (`SubshiftShadowing.lean`).
   - **Lemma 4.1, Theorem 4.2, and Proposition 4.3** (`ShadowingBySmallSetsOfBoundedCardinality.tex:417,460,473,493`): line 417 repeats $j_{m+1} - k_m \ge M$ with $1 \le m$ instead of $0 \le m$; line 460 prints `>` for `<` in $d(z, w) \le d(z, x_0) + d(w, x_0) < \varepsilon/2 + \varepsilon/2$; and line 493 prints $f^{m+j}(z_{j_0})$ for $f^{m+j_0}(z_{j_0})$ (`GeneralSystems.lean`).

## Mathematical Scope & Verification

Every formalizable definition, example, lemma, proposition, and theorem in `arXiv:2509.04312v1` (Sections 2–4; Section 5 poses six open questions with no theorem statements) is formalized inside `namespace Papers.arxiv_2509_04312` in Lean with standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorem axioms, and zero open-conjecture hypotheses:

1. **Neighborhood $N$-shadowing, $N$-shadowing, specification, and weak mixing** (`Preliminaries.lean`, inside `Papers.arxiv_2509_04312.Dynamics`):
   - Forward and two-sided finite-set $\varepsilon$-shadowing (`SetShadows`, `TwoSidedSetShadows`), $N$-shadowing (`HasNShadowing`, `HasTwoSidedNShadowing`), and Definition 2.1 neighborhood $N$-shadowing (`HasNeighborhoodNShadowing`, `HasTwoSidedNeighborhoodNShadowing`).
   - Equivalence of $1$-shadowing and neighborhood $1$-shadowing with standard shadowing, monotonicity in $N \le M$, forgetful implications to $N$-shadowing, two-sided-to-forward reduction, and invariance across topological conjugacies and compatible metrics on compact spaces.
   - Synchronized orbit-aligned specification (`HasOrbitSpecification`, aliasing canonical `Dynamics.HasOrbitSpecification`), equivalence with `Dynamics.HasSpecification` for surjective maps, topological mixing of surjective maps with specification, Furstenberg's return-time window intersection for topologically weakly mixing maps on Hausdorff spaces (cited from de Vries, Proposition 1.6.2), and dense small periodic sets (`HasDenseSmallPeriodicSets`).
2. **Symbolic cylinder metrics, subshift languages, SFT overlap, and Proposition 2.3** (`SymbolicPreliminaries.lean`, `SoficPresentations.lean`, inside `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`):
   - Canonical symmetric cylinder metric on $\mathcal{A}^{\mathbb{Z}}$ (`symmetricShiftMetricSpace`, instantiating `SymbolicDynamics.FullShift.Exhaustion.intStandard.cantorMetricSpace`, and `symmetricShiftDist_eq_sSup`) repairing the printed $\inf$ formula of Section 2 (line 200; see `## Formalization Notes`), shift homeomorphism (`Subshift.shiftHomeomorph`), and canonical subspace metrics on two-sided and forward subshifts.
   - Allowable length-$n$ words $\mathcal{B}_n(X)$, languages $\mathcal{B}(X)$, compactness gluing, and the Lind–Marcus word-overlap characterization of subshifts of finite type (`Subshift.isOfFiniteType_iff_exists_overlapZ`, `Subshift.isOfFiniteType_iff_exists_overlapNat`; see `## Formalization Notes` for the transposed variables on line 331 and the $2$-step SFT counterexamples `not_exists_suffix_overlap_no101SubshiftZ` and `not_exists_suffix_overlap_no101SubshiftNat`).
   - Labeled Markov and directed-multigraph presentations of two-sided sofic subshifts (`twoSidedLabeledMarkovShift`, `twoSidedLabeledEdgeShift`), mixing numbers, and Proposition 2.3 (`Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberZ`, `Subshift.IsSofic.isTopologicallyMixing_iff_hasMixingNumberNat`).
3. **Subshifts of quasi-finite type and neighborhood $2$-shadowing** (`SubshiftShadowing.lean`, inside `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`):
   - Definition 3.5 (`Subshift.IsQuasiFiniteTypeNumberZ`, `Subshift.IsQuasiFiniteTypeZ`, `Subshift.IsQuasiFiniteTypeNumberNat`, `Subshift.IsQuasiFiniteTypeNat`), implications from mixing numbers and finite type, and $2$-step binary SFT counterexamples (`no101SubshiftZ`, `no101SubshiftNat`) refuting the suffix-bounded overlap condition printed on line 331.
   - Theorem 3.7 (`Subshift.IsQuasiFiniteTypeZ.hasTwoSidedNeighborhoodNShadowing_two`, `Subshift.IsQuasiFiniteTypeNat.hasNeighborhoodNShadowing_two`) and metric-independent corollaries over compact discrete alphabets.
   - Theorem 3.2 (`Subshift.HasMixingNumberZ.hasTwoSidedNeighborhoodNShadowing_two`, `Subshift.IsSofic.hasTwoSidedNeighborhoodNShadowing_two_of_isTopologicallyMixing`) and Theorem 3.3 (`Subshift.HasMixingNumberNat.hasNeighborhoodNShadowing_two`, `Subshift.IsSofic.hasNeighborhoodNShadowing_two_of_isTopologicallyMixing`).
4. **Sofic subshift separation examples and intended-domain witnesses** (`SoficExamples.lean`, `TwoSidedExamples.lean`, inside `Papers.arxiv_2509_04312.SymbolicDynamics.FullShift`):
   - Example 3.1 (`ex31GraphSubshift`, `ex31TwoSidedSubshift`): disjoint-loop sofic subshifts on `{0, 1, 2}` exhibiting $2$-shadowing while failing neighborhood $N$-shadowing for all $N \in \mathbb{N}$ (and failing shadowing).
   - Examples 3.4 and 3.6 (`ex35GraphSubshift`, `ex35TwoSidedSubshift`, `evenShiftSubshift`, `evenShiftTwoSidedSubshift`): $4$-vertex, $7$-edge bridged sofic subshifts over `{0, 1, 2, 3, 4}` proved via projection onto the even shift to have quasi-finite type number $5$ and neighborhood $2$-shadowing while being neither mixing nor of finite type (`ex35GraphSubshift_sofic_qft_not_mixing_not_sft_hasNeighborhoodTwoShadowing`, `ex35TwoSidedSubshift_sofic_qft_not_mixing_not_sft_twoSidedNeighborhoodShadowing`).
   - General equality of two-sided and forward languages on predecessor-complete labeled graphs (`wordsOfLengthZ_twoSidedLabeledEdgeShift_eq_wordsOfLengthNat`, `languageZ_twoSidedLabeledEdgeShift_eq_languageNat`), derivation of specification from mixing numbers (`Subshift.HasMixingNumberZ.hasSpecification`), and a joint intended-domain witness on `evenShiftTwoSidedSubshift` simultaneously inhabiting Theorem 3.2, Theorem 3.7, Lemma 4.1, Theorem 4.2, and Proposition 4.3 (`evenShiftTwoSidedSubshift_section4_witness`).
5. **Neighborhood $2$-shadowing and mixing in general compact dynamical systems** (`GeneralSystems.lean`, inside `Papers.arxiv_2509_04312.Dynamics`):
   - Example 2.2 (`splitSqrtFun`): continuous piecewise square-root map on $[0, 1]$ satisfying $2$-shadowing (`splitSqrtFun_hasNShadowing_two`) while failing neighborhood $N$-shadowing for every $N \in \mathbb{N}$ (`not_hasNeighborhoodNShadowing_splitSqrtFun`) and failing standard shadowing.
   - Lemma 4.1 (`HasOrbitSpecification.infinite_of_compactSpace`, `HasSpecification.infinite_of_compactSpace`), Theorem 4.2 (`HasOrbitSpecification.hasNeighborhoodNShadowing_two_of_compactSpace`, `HasSpecification.hasNeighborhoodNShadowing_two_of_compactSpace`), and Proposition 4.3 (`HasNeighborhoodNShadowing.isTopologicallyMixing_of_weaklyMixing_denseSmallPeriodicSets`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2509.04312v1`) | Source Items | Lean 4 Module(s) |
| :--- | :--- | :--- |
| Section 2 | Definition 2.1, $1$-shadowing & monotonicity, specification, weak mixing | `Papers/arxiv_2509_04312/Preliminaries.lean` |
| Section 2 | Example 2.2 (`splitSqrtFun` on $[0, 1]$) | `Papers/arxiv_2509_04312/GeneralSystems.lean` |
| Section 2 | Full shift metric, $\mathcal{B}_n(X)$, $\mathcal{B}(X)$, sofic presentations, Proposition 2.3 | `Papers/arxiv_2509_04312/SymbolicPreliminaries.lean`, `Papers/arxiv_2509_04312/SoficPresentations.lean` |
| Section 3 | Lind–Marcus SFT overlap characterization & $2$-step SFT overlap counterexample | `Papers/arxiv_2509_04312/SymbolicPreliminaries.lean`, `Papers/arxiv_2509_04312/SubshiftShadowing.lean` |
| Section 3 | Theorem 3.2, Theorem 3.3, Definition 3.5, Theorem 3.7 | `Papers/arxiv_2509_04312/SubshiftShadowing.lean` |
| Section 3 | Example 3.1, Example 3.4, Example 3.6 (forward & two-sided) | `Papers/arxiv_2509_04312/SoficExamples.lean`, `Papers/arxiv_2509_04312/TwoSidedExamples.lean` |
| Section 4 | Lemma 4.1, Theorem 4.2, Proposition 4.3, intended-domain witness | `Papers/arxiv_2509_04312/GeneralSystems.lean`, `Papers/arxiv_2509_04312/TwoSidedExamples.lean` |
| Section 5 | Open Questions 5.1–5.6 (remarks only, no theorems) | — |
