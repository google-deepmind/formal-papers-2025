# Breaking Through the Classical Shannon Entropy Limit: A New Frontier Through Logical Semantics (`arXiv:2501.00612v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, deductive communication
protocols, constructive achievability bounds, information-theoretic converse lower bounds, and
semantic corollaries of Lastras et al. (`arXiv:2501.00612v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem`s and zero open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *Breaking through the classical Shannon entropy limit: A new frontier through logical semantics*
- **Author(s)**: Luis A. Lastras, Barry M. Trager, Jonathan Lenchner, Wojciech Szpankowski, Chai Wah Wu, Mark S. Squillante, Alexander Gray
- **Copyright**: Copyright © 2024 Luis A. Lastras, Barry M. Trager, Jonathan Lenchner, Wojciech Szpankowski, Chai Wah Wu, Mark S. Squillante, Alexander Gray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00612 (`arXiv:2501.00612v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All mathematical definitions, theorem statements, constructive coding protocols, and theoretical
corollaries in `science_arxiv_submission_12-31-24.tex`
(`arXiv:2501.00612v1`) are formalized inside `namespace Papers.arxiv_2501_00612` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Mathematical setup & Figure 1(b)–(e)**: $m$-variable propositional logic $\mathcal{L}_m$,
  semantic kernels $\kappa(s) \subseteq \{0, 1\}^m$, kernel characterizations of logical
  equivalence, entailment ($s \vdash q \iff \kappa(s) \subseteq \kappa(q)$), and mutual
  inconsistency, the exemplary DNF formula reconstruction map $\ell$ ($\kappa(\ell(K)) = K$),
  normalized kernel sizes $p_s, p_q, p_r$, the without-loss-of-generality reduction replacing
  $Q_m$ by $Q_m \land R_m$, one-way and $K$-round interactive deductive communication protocols,
  and the concrete $m = 2$ kernel diagrams of Figure 1(b)–(e).
- **Overview of results — Eq. (1) & Theorem 1**: logical semantic entropy
  $\Lambda(a, b) = a \log_2((a + b)/a) + b \log_2((a + b)/b)$, its coordinate monotonicity,
  homogeneity, joint concavity, and Jensen inequality; constructive upper bounds
  $\Lambda(p_s, p_r - p_q) + (3m + 5)/2^m = \Lambda(p_s, p_r - p_q) + O(m/2^m)$ for arbitrary
  joint distributions satisfying the entailment chain $S_m \vdash Q_m \vdash R_m$ in both the
  known-receiver one-way regime (via greedy weighted-average approximating-kernel codebooks) and
  the unknown-receiver $Q_m = S_m$ interactive regime (via low-collision hash binning with sizing
  rounds and collision rescue); and matching information-theoretic converse lower bounds
  $\Lambda(p_s, p_r - p_q)$ under the i.i.d. nested-kernel distribution for both one-way and
  arbitrary $K$-round interactive prefix-free protocols.
- **Theoretical corollaries & Figure 3**: *No Need to Know* (identical fundamental limit
  $\Lambda(p_s, p_r - p_s)$ whether or not Alice knows Bob's prior $R_m$), *The Less is More
  paradox* (strict inequality $\Lambda(p_s, p_r - p_q) < \min(\Lambda(p_s, p_r - p_s),
  \Lambda(p_q, p_r - p_q))$ for $0 < p_s < p_q < p_r$, finite-$m$ threshold, and reconstructed
  kernel sandwich $p_s \le |\kappa(\hat{S}_m)|/2^m \le p_q$), and *The price of misinformation*
  (cooperative misinformation model with disjoint kernels $\kappa(S_m) \cap \kappa(R_m) = \emptyset$,
  achievable upper bound $\Lambda(p_s, 1 - p_r - p_s) + (3m + 5)/2^m$, matching i.i.d. converse
  lower bound $\Lambda(p_s, 1 - p_r - p_s)$, strict penalty over ignorance for $p_r < 1/2$, and
  unbounded ratio $\Lambda(p_s, 1 - p_r - p_s)/\Lambda(p_s, p_r - p_s) \to \infty$ as
  $p_r \to p_s^+$).
- **Non-mathematical empirical plots**: The experimental bar charts in Figure 2 (*Empirical
  validation*, comparing practical linear/enumerative codes against off-the-shelf decision-tree
  compressors) are empirical evaluations and are not part of the mathematical formalization.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2501.00612v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| **Mathematical setup**: Propositional language $\mathcal{L}_m$, kernels $\kappa(s)$, equivalence, conjunction, entailment, exemplary map $\ell$, and Figure 1(b)–(e) | `Papers/arxiv_2501_00612/PropositionalKernel.lean` | `Assignment`, `Formula`, `kernel`, `semEquiv_iff_kernel_eq`, `entails_iff_kernel_subset`, `disjoint_kernel_iff_entails_and_bot`, `formulaOfKernel`, `kernel_formulaOfKernel`, `fig1Imp2`, `fig1NegOr2`, `fig1NotX2`, `fig1Conj2`, `fig1NotX1`, `kernel_fig1Imp2_eq_kernel_fig1NegOr2`, `normKernelSize_fig1Imp2`, `normKernelSize_fig1NotX2`, `kernel_and_normKernelSize_fig1Conj2`, `entails_fig1Conj2_fig1NotX1` |
| **Mathematical setup**: Correlated world observations ($Q_m \land R_m$ WLOG reduction), one-way & multi-round interactive protocols, prefix-free binary encodings, and normalized kernel sizes $p_s, p_q, p_r$ | `Papers/arxiv_2501_00612/PropositionalKernel.lean` | `normKernelSize`, `expectedNormKernelSize`, `query_entails_receiver_wlog`, `natToBits`, `bitsToNat`, `IsOneWayCorrect`, `IsOneWayWeakCorrect`, `IsOneWayPrefixFree`, `InteractiveProtocol`, `IsInteractiveCorrect`, `IsInteractiveWeakCorrect`, `IsInteractivePrefixFree` |
| **Mathematical setup — Probabilistic model**: I.i.d. nested-kernel distribution and joint non-vacuity | `Papers/arxiv_2501_00612/Converse.lean` | `localCellWeight`, `localCellPMF`, `iidAssignPMF`, `iidKernelPMF`, `iidFormulaPMF`, `expectedNormKernelSize_of_map_kernel_eq`, `entails_of_mem_support_of_map_kernel_eq`, `iidFormulaPMF_inhabits_converse_hypotheses` |
| **Overview of results — Eq. (1)**: Logical semantic entropy $\Lambda(a, b)$ and monotonicity/concavity/combinatorial properties | `Papers/arxiv_2501_00612/LogicalEntropy.lean` | `logicalSemanticEntropy`, `logicalSemanticEntropy_symm`, `logicalSemanticEntropy_eq_mul_binEntropy`, `logicalSemanticEntropy_mono_left`, `logicalSemanticEntropy_strictMono_left`, `logicalSemanticEntropy_mono_right`, `logicalSemanticEntropy_strictMono_right`, `concaveOn_logicalSemanticEntropy`, `sum_mul_logicalSemanticEntropy_le`, `choose_le_two_rpow_logicalSemanticEntropy`, `binEntropy_convex_sub_ge_logicalSemanticEntropy` |
| **Overview of results — Theorem 1 & Solution architecture (Achievability)**: Known-receiver approximating-kernel codebook & unknown-receiver interactive hash-binning protocol achieving $\Lambda(p_s, p_r - p_q) + O(m/2^m)$ | `Papers/arxiv_2501_00612/Achievability.lean` | `exists_covering_codebook`, `coveringCodebook`, `knownReceiverEncoder`, `knownReceiverDecoder`, `knownReceiver_prefixFree`, `knownReceiver_correct`, `knownReceiver_achievability`, `numBins`, `hashBinLen`, `HashCollides`, `exists_good_hash_family`, `unknownReceiverProtocol`, `unknownReceiverProtocol_correct`, `unknownReceiver_achievability` |
| **Overview of results — Theorem 1 (`\label{thm:core}`, Converse)**: Information-theoretic lower bound $\Lambda(p_s, p_r - p_q)$ under i.i.d. nested kernels (one-way & $K$-round interactive) | `Papers/arxiv_2501_00612/Converse.lean` | `knownReceiver_converse`, `knownReceiver_converse_of_strong`, `knownReceiver_converse_self`, `interactive_to_oneWay_simulation`, `unknownReceiver_converse`, `unknownReceiver_converse_of_strong`, `unknownReceiver_converse_self` |
| **No Need to Know**: Identical fundamental limit $\Lambda(p_s, p_r - p_s)$ with or without sender knowledge of $R_m$ when $Q_m = S_m$ | `Papers/arxiv_2501_00612/Converse.lean`, `Papers/arxiv_2501_00612/Achievability.lean` | `no_need_to_know_converse`, `knownReceiver_achievability`, `unknownReceiver_achievability` |
| **The Less is More paradox** & Figure 3(a): Strict cost reduction below $\min(\Lambda(p_s, p_r - p_s), \Lambda(p_q, p_r - p_q))$ and reconstructed kernel sandwich | `Papers/arxiv_2501_00612/LogicalEntropy.lean`, `Papers/arxiv_2501_00612/Converse.lean` | `less_is_more_strict_lt`, `less_is_more_le`, `less_is_more_reconstructed_size_between`, `less_is_more_finite_m_threshold`, `less_is_more_kernel_sandwich` |
| **The price of misinformation** & Figure 3(b)–(d): Cooperative misinformation limit $\Lambda(p_s, 1 - p_r - p_s)$, strict penalty for $p_r < 1/2$, and divergence as $p_r \to p_s^+$ | `Papers/arxiv_2501_00612/LogicalEntropy.lean`, `Papers/arxiv_2501_00612/Achievability.lean`, `Papers/arxiv_2501_00612/Converse.lean` | `misinfoEncoder`, `misinfoDecoder`, `misinformation_achievability`, `iidMisinfoKernelPMF`, `iidMisinfoFormulaPMF`, `iidMisinfoFormulaPMF_inhabits_converse_hypotheses`, `misinformation_converse_weak`, `misinformation_converse`, `misinformation_gt_ignorance_iff`, `tendsto_misinformation_div_ignorance_atTop`, `price_of_misinformation_converse_gt_ignorance`, `price_of_misinformation_unbounded_ratio` |
