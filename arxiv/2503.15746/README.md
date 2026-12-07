# Polluted Modified Bootstrap Percolation (`arXiv:2503.15746`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Janko Gravner, Alexander Holroyd, Sangchul Lee, and David Sivakoff,
*Polluted Modified Bootstrap Percolation* (`arXiv:2503.15746`, *Electronic Communications in
Probability*, 2025, DOI `10.1214/25-ecp713`).

## Source & Attribution

- **Title**: *Polluted Modified Bootstrap Percolation*
- **Author(s)**: Janko Gravner, Alexander Holroyd, Sangchul Lee, David Sivakoff
- **Copyright**: Copyright © 2025 Janko Gravner, Alexander Holroyd, Sangchul Lee, David Sivakoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15746 (`arXiv:2503.15746v1`); DOI: https://doi.org/10.1214/25-ecp713; Electronic Communications in Probability (Rank #142)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2503_15746` and are proved **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or
megatheorems. In particular, every cited external ingredient used in the paper's upper-bound proof
— the Liggett–Schonmann–Stacey stochastic-domination reduction (replaced here by a direct Peierls
contour argument on the macro-lattice `orientedInfEvent` from `PaperLib`), Aizenman–Lebowitz /
droplet-diameter bounds, and the planar blocking construction — is proved from first principles in
Lean 4.

The formalization establishes all compiled results in `main.tex`
(with Theorem 1.1 and Theorem 1.2 proved for both the standard modified bootstrap dynamics and the
vertical-pair augmented dynamics of `main.tex:514-518`). Lemma 2.2 (`\label{lemma:blocking}`,
`main.tex:491-502`) fails as literally stated for $k = 3$ and is logged in [Formalization Notes](#formalization-notes)
with a formal counterexample (`Papers.arxiv_2503_15746.lemma_blocking_counterexample_k3_m5`) and
sharp repair (`3 * blockHeight m ε p ≤ vertProtHeight k ε p`), which holds for the upper-bound choice
$k = 7, m = 37$ used to establish Theorem 1.1 unconditionally.

## Main Results

- **Theorem 1.1 (`\label{thm:ub}`, `main.tex:250-257`)**:
  - `Papers.arxiv_2503_15746.tendsto_originOccProb_zero`: there exists $C > 0$ such that
    $\mathbb{P}_{p(q), q}((0,0) \text{ is eventually occupied}) \to 0$ as $q \to 0^+$ whenever
    $0 \le p(q)$, $p(q) + q \le 1$, and $q \ge C p(q)^2 / \log(1 / p(q))$.
  - `Papers.arxiv_2503_15746.originOccProb_le`: uniform $(\gamma, q_0)$ decay form.
  - `Papers.arxiv_2503_15746.tendsto_originVertAugOccProb_zero` and `originVertAugOccProb_le`:
    stronger bounds for the vertical-pair augmented dynamics (`main.tex:514-518`).
  - `Papers.arxiv_2503_15746.exists_upperBound_regime_witness`: joint non-vacuity witness inside the
    upper-bound parameter regime.
- **Theorem 1.2 (`\label{thm:lb}`, `main.tex:259-269`)**:
  - `Papers.arxiv_2503_15746.tendsto_originOccProb_one`: $\mathbb{P}_{p, q(p)}((0,0) \text{ is
    eventually occupied}) \to 1$ as $p \to 0^+$ whenever $0 \le q(p)$, $p + q(p) \le 1$, and
    $q(p) \le p^2 / (\log(1/p)(\log \log (1/p))^4)$.
  - `Papers.arxiv_2503_15746.originOccProb_ge_one_sub`: uniform $(\varepsilon, p_0)$ convergence
    bound.
  - `Papers.arxiv_2503_15746.tendsto_originVertAugOccProb_one`: extension to the vertical-pair
    augmented dynamics by monotonicity (`main.tex:518`).
  - `Papers.arxiv_2503_15746.exists_lowerBound_regime_witness`: joint non-vacuity witness inside
    the lower-bound parameter regime.
- **Section 2 Results**:
  - **Lemma 2.1**: `Papers.arxiv_2503_15746.prob_isSafeBlock_ge`.
  - **Repaired Lemma 2.2**:
    `Papers.arxiv_2503_15746.mbpFinal_eq_on_compl_aboveBlocking` and
    `Papers.arxiv_2503_15746.mbpVertAugFinal_eq_on_compl_aboveBlocking`.
  - **Counterexample to unaugmented Lemma 2.2**:
    `Papers.arxiv_2503_15746.lemma_blocking_counterexample_k3_m5`.
  - **Finite droplet bound**: `Papers.arxiv_2503_15746.exists_square_six_occupied_of_vertAug_diam_ge_nine`
    and `exists_square_six_occupied_of_diam_ge_nine`.
- **Section 3 Results**:
  - **Lemma 3.1**:
    `Papers.arxiv_2503_15746.mbpFinal_eq_off_of_neighbors_eventuallyOccupied`.
  - **Lemma 3.2**:
    `Papers.arxiv_2503_15746.eventuallyOccupied_of_isGoodSquare` and `eventuallyOccupied_of_isGoodBox`.
  - **Lemma 3.3**: `Papers.arxiv_2503_15746.tendsto_prob_isGoodBox`,
    `tendsto_prob_not_isGoodBox`, and `prob_isGoodBox_ge_one_sub`.

## Module Map

- `Papers/arxiv_2503_15746.lean`: top-level import bundle.
- `Papers/arxiv_2503_15746/Defs.lean`: `SiteState`, discrete rectangles, lattice distances, modified
  bootstrap dynamics (`mbpStep`, `mbpIter`, `EventuallyOccupied`, `mbpFinal`), locality, and symmetries.
- `Papers/arxiv_2503_15746/Measure.lean`: vertical-pair augmented dynamics (`mbpVertAugStep`),
  product measure `pollutedMeasure`, cylinder probabilities, `originOccProb`, and Section 3
  good-box definitions (`(G1)`–`(G6)`).
- `Papers/arxiv_2503_15746/SafeBlocks.lean`: Section 2 block dimensions, `(S1)`–`(S3)` safe blocks,
  symmetries, and Lemma 2.1 (`prob_isSafeBlock_ge`).
- `Papers/arxiv_2503_15746/BlockingPath.lean`: `IsValidBlockPath`, turn-index sequences,
  `aboveBlocking`, `blockingStructure`, and `IsBlockingWall` / `IsBlockingWallSeg` constructions.
- `Papers/arxiv_2503_15746/VertAugFinal.lean`: `overrideOn`, `mbpVertAugFinal` fixed-point API,
  and `gridGraphZ2`-component initial-occupation lemmas.
- `Papers/arxiv_2503_15746/StoppingInfection.lean`: repaired Lemma 2.2 for standard and
  vertical-pair augmented dynamics.
- `Papers/arxiv_2503_15746/BlockingCounterexample.lean`: counterexample to unaugmented Lemma 2.2 at
  $k = 3, m = 5, \varepsilon = \delta = 1, p = 1/100$.
- `Papers/arxiv_2503_15746/Droplet.lean`: rectangle-merging proof bounding finite occupied droplet
  diameters.
- `Papers/arxiv_2503_15746/SealedDiamond.lean`: four-quadrant sealed-tail diamond protective region
  for `mbpVertAugFinal`.
- `Papers/arxiv_2503_15746/MacroPercolation.lean`: macro-lattice tile embedding, block-$\sigma$
  measurability, Peierls contour bounds, and path lifting to `IsBlockingWallSeg`.
- `Papers/arxiv_2503_15746/DiamondEvents.lean`: side-bar / diamond-trial probability bounds, initial
  strip probabilities, and finite-box six-occupied / center union bounds.
- `Papers/arxiv_2503_15746/UpperBound.lean`: assembly of Theorem 1.1 (`originOccProb_le`,
  `tendsto_originOccProb_zero`), vertical-augmented remark, and joint witness.
- `Papers/arxiv_2503_15746/InfectingOrigin.lean`: Lemma 3.1 (`lemma:key`), outside boundary
  intervals, and Lemma 3.2 (`lemma:spread`).
- `Papers/arxiv_2503_15746/GoodBoxes.lean`: block-$\sigma$-algebra measurability of good boxes and
  Lemma 3.3 (`lemma:good-boxes`).
- `Papers/arxiv_2503_15746/LowerBound.lean`: backward oriented-percolation infection argument,
  Theorem 1.2 (`tendsto_originOccProb_one`), vertical-augmented monotonicity, and joint witness.

## Formalization Notes

This file records the mathematical statement discrepancy found while formalizing Janko Gravner,
Alexander Holroyd, Sangchul Lee, and David Sivakoff, *Polluted Modified Bootstrap Percolation*
(`arXiv:2503.15746`, DOI `10.1214/25-ecp713`). All remaining compiled definitions, lemmas, and
theorems in `main.tex` are formalized faithfully in `Papers/arxiv_2503_15746/`.

### Lemma 2.2 (`\label{lemma:blocking}`, `main.tex:491-502`): Vertical Corridor Height Requirement

- **Location in source**: Section 2 (`Stopping the infection`), `main.tex:278-298`, `main.tex:481-502`.
- **Statement discrepancy**:
  In Section 2, lattice blocks $R_z$ have width $M = \lfloor \delta p^{-1} \log p^{-1} \rfloor$ and
  height $N = 2m \lceil \varepsilon / (m p) \rceil$, and a safe block requires a vertical protective
  rectangle of width $m$ and height $H_V = k \lceil \varepsilon p^{-1} \rceil$ extending downward
  from the top edge of $R_z$ (condition (S2), `main.tex:296`), together with a horizontal protective
  rectangle of height $m$ in the bottom half of $R_z$ (condition (S3), `main.tex:297`). Lemma 2.2
  (`main.tex:491-502`) assumes $k \ge 3$, $m \ge 4$ (with odd $m$ from `main.tex:278`, so $m \ge 5$),
  and a bi-infinite path of safe blocks $z_i$ with $z_{i+1} - z_i \in \{e_1, e_2\}$ making at most
  two consecutive steps in the same direction, and asserts that if every occupied cluster of
  $\xi_c$ has $\ell^\infty$-diameter at most $m/4$, then $\xi_o$ and $\xi_c$ agree on $A^c$.

  When a path makes two consecutive vertical steps ($z_{i+1} = z_i + e_2$, $z_{i+2} = z_i + 2e_2$)
  between a turn block $z_i$ and the next turn block $z_{i+3}$ (as allowed by `main.tex:489`), the
  vertical distance between the horizontal core of $z_{i+3}$ (which can lie near the top of the
  bottom half of $R_{z_{i+3}}$) and the horizontal core of $z_i$ (which can lie near the bottom of
  $R_{z_i}$) can be as large as $\frac{5}{2}N$ (and the full vertical jump across three block rows
  is $3N$). For small $k$ (for instance $k = 3$), $H_V = k \lceil \varepsilon p^{-1} \rceil$ can be
  strictly smaller than $3N$ (indeed, as small as $\approx \frac{3}{2}N$), so the vertical
  protective core does not overlap the preceding horizontal protective core. An open vertical
  gap remains below the thick blocking structure, allowing sites in $A$ to assist an occupied
  site just outside $A$ and infect sites in $A^c$ under $\xi_o$ that remain open under $\xi_c$.
- **Counterexample (`Papers/arxiv_2503_15746/BlockingCounterexample.lean`)**:
  Under standard Lean axioms, `Papers.arxiv_2503_15746.lemma_blocking_counterexample_k3_m5`
  constructs an explicit valid bi-infinite block path $z$ (`IsValidBlockPath z`) and initial
  configuration $\xi_0$ for $m = 5$, $k = 3$, $\varepsilon = \delta = 1$, $p = 1/100$ (where
  $N = 200$ and $H_V = 300 < 600 = 3N$), proves that every block $R_{z_i}$ is safe
  (`IsSafeBlock 5 3 1 1 (1/100) (z i) ξ₀`), and shows that for every valid `(S1)`–`(S3)` witness
  choice at the turn blocks, every occupied cluster of `mbpFinal ξ_c` has $\ell^\infty$-diameter
  $0 \le 5/4$, while $u = (M + 10, 101) \notin A$ satisfies
  `mbpFinal ξ_o u = .occupied ≠ .openSite = mbpFinal ξ_c u`.
- **Repair and downstream impact (`Papers/arxiv_2503_15746/StoppingInfection.lean`)**:
  Adding the hypothesis `3 * blockHeight m ε p ≤ vertProtHeight k ε p` (i.e. $3N \le H_V$, which
  holds in the small-$p$ regime whenever $k \ge 7$ and $p \le \varepsilon / (6m)$, since
  $N \le 2\varepsilon / p + 2m$) ensures that every vertical protective segment reaches past the
  preceding horizontal core, closing the vertical gap. Both the standard-dynamics statement
  (`Papers.arxiv_2503_15746.mbpFinal_eq_on_compl_aboveBlocking`) and its vertical-pair augmented
  counterpart (`Papers.arxiv_2503_15746.mbpVertAugFinal_eq_on_compl_aboveBlocking`) are proved
  under this sharp hypothesis, and Theorem 1.1 (`originOccProb_le`, `tendsto_originOccProb_zero`,
  and their vertical-pair augmented analogues) is proved in full by choosing $k = 7$, $m = 37$ in
  `MacroPercolation.lean` and `UpperBound.lean`.
