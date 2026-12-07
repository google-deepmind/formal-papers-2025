# On the 1-Leg Donaldson–Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-Vertex (`arXiv:2512.24196v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). All sound definitions, lemmas,
propositions, theorems, corollaries, and remarks in the compiled paper are formalized alongside
standard-Lean-axiom counterexamples refuting four printed source equations—including the literal
first- and second-leg equations of Theorems 1.1/4.32 and 1.2/4.35 for every $m \ge 1$—together
with sharp mathematical repairs and all downstream results; see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *On the 1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex*
- **Author(s)**: Yijie Lin
- **Copyright**: Copyright © 2026 Yijie Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24196 (`arXiv:2512.24196`, formalized `arXiv:2512.24196v2`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every compiled mathematical definition, construction, remark, lemma, proposition, theorem, and
corollary in `On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex`
(lines 1–2995, up to `\end{document}`) is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) either verbatim or—for the four source discrepancies detailed
below—via both explicit standard-Lean-axiom counterexample theorems disproving the literal printed
statements and sharp repaired theorems establishing the corrected statements and all downstream
consequences:

1. **Lemma 2.1(ii) (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex:253`, `arXiv:2512.24196v2`)**:
   under `0`-indexed columns $(\lambda'_0, \lambda'_1, \dots)$, condition `(ii)` prints
   $\lambda'_i - \mu'_i \in \{0, 1\}$ for $i \ge 1$, omitting $i = 0$. Refuted by
   `Papers.arxiv_2512_24196.lemma2_1_unrepaired_counterexample` (`VertexOperators.lean`) at
   $\lambda = (1, 1)$, $\mu = \emptyset$; repaired across all $i \ge 0$ (`∀ i : ℕ`) in
   `Papers.arxiv_2512_24196.lemma2_1_interlacing_tfae` and
   `Papers.arxiv_2512_24196.lemma2_1_interlacing_int_tfae`.
2. **Theorem 2.21 (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex:560`, `arXiv:2512.24196v2`, citing Bryan–Cadman–Young Theorem 12)**:
   swaps $\nu'$ and $\nu$ between the two skew Schur factors, writing
   $\overline{s_{\lambda'/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu'})} \cdot s_{\mu/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu})$.
   Refuted at $n = 2$, $\lambda = (1)$, $\mu = \emptyset$, $\nu = (2)$ by
   `Papers.arxiv_2512_24196.theorem2_21_line560_counterexample` (`OrbifoldZnGeneralVertex.lean`);
   repaired and proved with $\tilde{\mathbf{q}}_{\bullet - \nu}$ in the conjugated $\lambda'/\eta$
   factor and $\tilde{\mathbf{q}}_{\bullet - \nu'}$ in the $\mu/\eta$ factor in
   `Papers.arxiv_2512_24196.dtZnVertex_general` (and all downstream specializations
   `Papers.arxiv_2512_24196.dtZnVertex_four_general`,
   `Papers.arxiv_2512_24196.lemma4_34_z4_one_leg`,
   `Papers.arxiv_2512_24196.theorem4_35_z2z2_one_leg_leg3`,
   `Papers.arxiv_2512_24196.theorem4_35_z2z2_one_leg_repaired`, and
   `Papers.arxiv_2512_24196.corollary4_36_rpc_withleg`).
3. **Theorems 1.1 & 4.32 (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex:179-181,188-189,2746-2748,2755-2756`, `arXiv:2512.24196v2`) and Theorems 1.2 & 4.35 (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex:203-204,2879-2880`, `arXiv:2512.24196v2`)**:
   the third-leg equations (`Papers.arxiv_2512_24196.theorem4_32_z2z2_z4_leg3`,
   `Papers.arxiv_2512_24196.theorem4_35_z2z2_one_leg_leg3`) hold verbatim for all
   $m \in \mathbb{N}$; the verbatim printed first-leg and second-leg equations double-apply the
   cyclic variable shift of Remark 2.19 on both sides simultaneously and are refuted for every
   $m \ge 1$ (covering all residue classes modulo $4$) by
   `Papers.arxiv_2512_24196.theorem4_32_leg1_printed_counterexample`,
   `Papers.arxiv_2512_24196.theorem4_32_leg2_printed_counterexample`,
   `Papers.arxiv_2512_24196.theorem4_35_leg1_printed_counterexample`, and
   `Papers.arxiv_2512_24196.theorem4_35_leg2_printed_counterexample` (`OneLegVertex.lean`), while
   the sharp cyclic repairs (in both permuted-LHS and unpermuted-LHS forms) are proved for all
   $m \in \mathbb{N}$ in `Papers.arxiv_2512_24196.theorem4_32_z2z2_z4_repaired` and
   `Papers.arxiv_2512_24196.theorem4_35_z2z2_one_leg_repaired` (plus
   `Papers.arxiv_2512_24196.oneLegVertex_nonvacuity`).
4. **Lemma 4.30 proof index note (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex:2711`, `arXiv:2512.24196v2`)**:
   the statement of Lemma 4.30 holds verbatim (`Papers.arxiv_2512_24196.lemma4_30_rpcMinus_eq_z4`,
   `DiagStaircase.lean`); inside the proof for $m \equiv 1 \pmod 4$, the display for
   $C_7(\{q_\star\}; m)$ prints $\widehat{\mathbf{M}}_2(q q_c^{-1}, q; \frac{m-1}{2})$ instead of
   $\widehat{\mathbf{M}}_2(q q_c^{-1}, q; \frac{m-1}{2} - 1)$
   (`Papers.arxiv_2512_24196.lemma430FactorC7` in `MacMahonRatios.lean`), which aligns with the
   $\widehat{\mathbf{M}}_2$ shift and completes
   `Papers.arxiv_2512_24196.lemma430FactorC7_mul_C8_inv`.

Section 5 (`Future work`) is prose-only.

## Module Map

- **Shared `PaperLib` foundations**:
  - `PaperLib/AlgebraicGeometry/DonaldsonThomas/MacMahon.lean`: multivariate formal power
    series Laurent field `FormalSeriesField`, MacMahon functions $\mathbf{M}$,
    $\widetilde{\mathbf{M}}$, $\widehat{\mathbf{M}}$ and truncated variants.
  - `PaperLib/AlgebraicGeometry/DonaldsonThomas/InterlacingMaya.lean`: `YoungDiagram`
    interlacing, vertical strips, Maya/edge sequences, `sliceRay`, and staircase `diagSliceColor`.
  - `PaperLib/AlgebraicGeometry/DonaldsonThomas/AsymptoticPartition.lean`: asymptotic 3D
    partitions with three-leg boundary profiles and orbifold coloring generating series.
- **Paper formalization (`Papers/arxiv_2512_24196/`)**:
  - `MacMahonRatios.lean`: $\Phi$, $\Upsilon$, zero-leg formulas, $C_1$–$C_8$, and cancellations.
  - `VertexOperators.lean`: §2.1 vertex operators, bialgebra shifts, and exchange laws.
  - `PyramidPartitions.lean`: §2.2 conifold/orbifold quiver $P$, pyramid partitions, diagonal and
    antidiagonal interlacing characterizations.
  - `OrbifoldZnNotations.lean`, `OrbifoldZnFormula.lean`, `OrbifoldZnVertex.lean`,
    `OrbifoldZnChainBounds.lean`, `OrbifoldZnGeneralVertex.lean`: §2.3 orbifold DT
    $\mathbb{Z}_n$-vertex formula, specializations, and $\mathbb{Z}_2\times\mathbb{Z}_2$
    symmetries.
  - `RestrictedConfigs.lean`, `SymmetricInterlacing.lean`: §3.1–§3.3 restricted pyramid
    configurations $\mathfrak{RP}_\pm(\nu, l)$, interlacing bijections, and uniqueness for
    staircases.
  - `TransferMatrix.lean`, `StaircaseTransfer.lean`: §4.1 bi-infinite transfer-matrix method,
    operator factorizations for $\nu = (m, \dots, 1)$, and Lemmas 4.13–4.15.
  - `AntidiagInfiniteOps.lean`, `AntidiagExchange.lean`, `AntidiagEMoves.lean`,
    `AntidiagStaircase.lean`: §4.2 $E$-moves and Lemma 4.23 linking
    $V^{\mathbb{Z}_2\times\mathbb{Z}_2}_{\emptyset\emptyset\nu}$ to $Z_{\mathfrak{RP}_+(\nu)}$.
  - `DiagEvenProducts.lean`, `DiagInfiniteOps.lean`, `DiagExchange.lean`, `DiagStaircase.lean`:
    §4.3 $E$-moves and Lemma 4.30 linking $Z_{\mathfrak{RP}_-(\nu)}$ to
    $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}$.
  - `Z4OneLeg.lean`, `OneLegVertex.lean`: §4.4 Lemma 4.34, Remark 4.31, Theorem 2.20, Remark 4.33,
    Theorems 1.1/4.32, Theorems 1.2/4.35, Corollary 4.36, and non-vacuity checks.
