# Projection Head is Secretly an Information Bottleneck (`arXiv:2503.00507v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the information-theoretic analysis of projection heads in contrastive
representation learning from Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei Wang, and Yisen Wang,
*Projection Head is Secretly an Information Bottleneck* (`arXiv:2503.00507v2`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies and mathematical clarifications identified while
formalizing Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei Wang, and Yisen Wang, *Projection Head is
Secretly an Information Bottleneck* (`arXiv:2503.00507v2`, `camera_ready.tex`).

### 1. Reversed Mutual Information Inequality in Appendix B.9 (`camera_ready.tex:865`)

- **Source location**: `camera_ready.tex`, Appendix B.9
  (*Correlation Between the Online Accuracy of Encoder and Projector Features*), line 865:
  > *"This further implies that although the inequality $I(Y;Z_1) \leq I(Y;Z_2)$ holds,
  > maximizing $I(Y;Z_2)$ does not necessarily mean maximizing $I(Y;Z_1)$."*
- **Note**: Under the paper's five-stage discrete Markov information flow
  $Y \to X \to Z_1 \to Z_2 \to R$ (`camera_ready.tex:138`, Figure 1), the subsequence
  $Y \to Z_1 \to Z_2$ is a Markov chain (`isDiscreteMarkovChain_Y_Z1_Z2` in
  `Papers/arxiv_2503_00507/Defs.lean`). By the Shannon Data Processing Inequality, the inequality
  points in the opposite direction:
  $$I(Y; Z_2) \le I(Y; Z_1),$$
  with strict inequality $I(Y; Z_2) < I(Y; Z_1)$ whenever the projector discards task-relevant
  information (`I(Y; Z₁ ∣ Z₂) > 0`). Indeed, the surrounding prose in Appendix B.9 and Theorem 3.2
  (`I(Y; Z_1) ≤ I(Y; Z_2) + H(Z_1 \mid Z_2)`) rely on $I(Y; Z_1)$ exceeding $I(Y; Z_2)$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2503_00507.downstream_information_sandwich` in
    `Papers/arxiv_2503_00507/InformationBounds.lean` establishes the two-sided inequality
    $I(Y; Z_2) \le I(Y; Z_1) \le I(Y; Z_2) + H(Z_1 \mid Z_2)$ for every finite-alphabet Markov
    chain $Y \to X \to Z_1 \to Z_2 \to R$.
  - `Papers.arxiv_2503_00507.exists_fin_five_strict_downstream_gap` in
    `Papers/arxiv_2503_00507/InformationBounds.lean` constructs an explicit five-stage discrete
    Markov chain on four uniform independent Bernoulli bits satisfying all standing hypotheses
    with $I(Y; Z_2) = 2 \log 2 < 3 \log 2 = I(Y; Z_1)$, giving a counterexample to $I(Y; Z_1) \le I(Y; Z_2)$.

### 2. Proof-Step Typography and Internal Cross-References

1. **Lemma A.2 proof (`camera_ready.tex:539`)**: Along $Z_1 \to Z_2 \to R$, the proof text states
   $I(Z_1; R \mid Z_2) = 0$ and $I(Z_2; R \mid Z_1) = 0$ and then evaluates
   $I(R; Z_2) + I(R; Z_1 \mid Z_2) = I(R; Z_1, Z_2)$ (`camera_ready.tex:541`). The second vanishing
   conditional mutual information is $I(R; Z_1 \mid Z_2) = 0$ (not $I(Z_2; R \mid Z_1) = 0$, which
   does not hold along $Z_1 \to Z_2 \to R$ in general). Formalized cleanly in
   `Papers.arxiv_2503_00507.condMutualInfo_R_Z1_given_Z2_eq_zero` and
   `Papers.arxiv_2503_00507.information_processing` (`Papers/arxiv_2503_00507/Defs.lean`).
2. **Appendix C lemma reference (`camera_ready.tex:954`)**: The proof of Theorem 4.1 cites `lemma \ref{lem-1}` for $H(R \mid Z_2) = H(R \mid Z_2, Z_1)$ along
   $Z_1 \to Z_2 \to R$; in the paper's numbering, `\label{lem-1}` (`camera_ready.tex:503`)
   concerns $Y \to Z_1 \to R$, whereas the $Z_1 \to Z_2 \to R$ Markov step is `\label{lem-2}`
   (`camera_ready.tex:527`, formalized via `isDiscreteMarkovChain_Z1_Z2_R`).
3. **Matrix-based Rényi entropy at $\alpha = 1$ (`camera_ready.tex:219-226, 815-818`)**:
   Definition 3.3 writes
   $H_\alpha(A) = \frac{1}{1-\alpha}\log\mathrm{tr}((A/n)^\alpha)$ for $\alpha > 0$, leaving
   $\alpha = 1$ indeterminate until Appendix B.6 defines $H_1(A) = -\mathrm{tr}((A/n)\log(A/n))$.
   `Papers.arxiv_2503_00507.matrixRenyiEntropy` in
   `Papers/arxiv_2503_00507/MatrixSurrogate.lean` unifies both branches and
   `Papers.arxiv_2503_00507.continuousAt_matrixRenyiEntropy_one` proves continuity at $\alpha = 1$
   for positive semidefinite unit-diagonal matrices (in particular, row-normalized feature Gram
   matrices $\hat{Z}\hat{Z}^\top$).

## Source & Attribution

- **Title**: *Projection Head is Secretly an Information Bottleneck*
- **Author(s)**: Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei Wang, Yisen Wang
- **Copyright**: Copyright © 2025 Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei Wang, Yisen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00507 (`arXiv:2503.00507v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, auxiliary lemmas, and theorems in
`camera_ready.tex` (`arXiv:2503.00507v2`), proved unconditionally
under standard Lean axioms:

- **Contrastive information flow & auxiliary lemmas** (`Section 3.1`, `Figure 1`, `Lemma A.1`,
  `Lemma A.2`): five-stage discrete Markov chain $Y \to X \to Z_1 \to Z_2 \to R$ on finite
  alphabets (`InformationTheory.IsDiscreteMarkovChain`), subchain extraction, information cutoff
  $I(Y; R \mid Z_1) = 0$ and $I(Y; Z_2 \mid Z_1) = 0$, and data processing
  $I(Z_1; R) \le I(Z_1; Z_2)$ and $I(Z_1; R) \le I(Z_2; R)$.
- **Downstream task performance bounds** (`Theorem 3.1` / `\label{theorem-1}`,
  `Theorem 3.2` / `\label{theorem-2}`, `Appendix A.2–A.3`): lower bound
  $I(Z_1; R) - I(Z_1; Z_2) + I(R; Y) \le I(Y; Z_1)$, upper bound
  $I(Y; Z_1) \le I(Y; Z_2) - I(Z_1; Z_2) + H(Z_1)$, two-sided sandwich
  $I(Y; Z_2) \le I(Y; Z_1) \le I(Y; Z_2) + H(Z_1 \mid Z_2)$, identity-projector specialization
  $Z_2 = Z_1$, and explicit finite-alphabet non-vacuity and strictness witnesses.
- **Matrix-based Rényi entropy and bottleneck regularizer** (`Definition 3.3` / `\label{matrix entropy}`,
  `Definition 3.4` / `\label{matrix mutual information}`, `Section 4.1`, `Appendix B.2`,
  `Appendix B.6`): matrix $\alpha$-order Rényi entropy $H_\alpha(A)$ (unifying $\alpha \ne 1$ and
  the $\alpha = 1$ von Neumann case), Hadamard-product mutual information $I_\alpha(A; B)$,
  row-normalized feature Gram matrices $\hat{Z}\hat{Z}^\top$, Schur/Hadamard closure,
  spectral bounds $0 \le H_\alpha(A) \le \log n$, closed SVD-free $\alpha = 2$ trace-square
  formulas, continuity as $\alpha \to 1$, and regularized SimCLR / Barlow Twins objectives.
- **Discretized and sparse projectors** (`Theorem 4.1` / `\label{theorem-3}`, `Section 4.2.1`,
  `Section 4.2.2`, `Appendix C`): lower bound
  $-H(Z_2) + I(Z_2; R) + I(R; Y) \le I(Y; Z_1)$, Finite Scalar Quantization (FSQ) range
  cardinality $2\lfloor L/2 \rfloor + 1$, single-point collapse for $L \le 1$, quantized entropy
  cap $H(Z_2) \le d \log(2\lfloor L/2 \rfloor + 1)$, and top-$k$ sparse autoencoder projector
  support bounds and deterministic data-processing bottleneck.

Empirical training runs, ResNet-18 benchmarks, and dataset accuracy tables on CIFAR-10, CIFAR-100,
and ImageNet-100 (`Sections 3.3, 4.1–4.3`, `Appendix B`) are experimental evaluations rather than
mathematical theorems and are outside the theorem scope (the mathematical definitions of the
surrogate metrics and loss functions evaluated in those experiments are formalized in
`MatrixSurrogate.lean` and `ProjectorRegularization.lean`).

## Module Map

- [`Papers/arxiv_2503_00507.lean`](Papers/arxiv_2503_00507/): root module re-exporting the formalization.
- [`Papers/arxiv_2503_00507/Defs.lean`](Papers/arxiv_2503_00507/Defs.lean): five-stage Markov flow `flowChain Y X Z₁ Z₂ R`,
  three-stage subchains `triFlowChain`, `information_cutoff`, and
  `information_processing`.
- [`Papers/arxiv_2503_00507/MatrixSurrogate.lean`](Papers/arxiv_2503_00507/MatrixSurrogate.lean): `matrixRenyiEntropy`, `matrixMutualInfo`,
  `featureGram`, `HasUnitRows`, `bottleneckRegularizer`, spectral $[0, \log n]$ bounds, closed
  $\alpha = 2$ formulas, and $\alpha \to 1$ continuity.
- [`Papers/arxiv_2503_00507/InformationBounds.lean`](Papers/arxiv_2503_00507/InformationBounds.lean):
  `downstream_lower_bound`, `downstream_upper_bound`,
  `downstream_information_sandwich`, `downstream_lower_bound_id_projector`, and non-vacuity
  witnesses `exists_nondegenerate_contrastive_flow` and `exists_fin_five_strict_downstream_gap`.
- [`Papers/arxiv_2503_00507/ProjectorRegularization.lean`](Papers/arxiv_2503_00507/ProjectorRegularization.lean):
  `rowNormalize`, `infoNCESampleLoss`, `simclrBatchLoss`, `barlowTwinsLoss`,
  `simclrRegularizedLoss`, `barlowTwinsRegularizedLoss`, `discretized_projector_lower_bound`, `fsqCoord`, `fsqProjector`, `fsqQuantized`, `fsq_downstream_lower_bound`,
  `topKIndices`, `topKActivation`, `sparseAutoencoderProjector`, and
  `sparseAutoencoder_bottleneck_dpi`.
- `## Formalization Notes`: formalization notes and source discrepancies.
- [`PaperLib/InformationTheory/Entropy/DataProcessing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/DataProcessing.lean):
  reusable global Markov separation, subchain/time-reversal invariance, and discrete Shannon data
  processing inequality on `InformationTheory.IsDiscreteMarkovChain`.
