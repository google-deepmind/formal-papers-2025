# Trigonometric Ratios Can Prove the Pythagorean Theorem (`arXiv:2506.06304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper by Shoya Kise, Takesa Uehara, and Takashi Shinzato.

## Formalization Notes

All statements below are verified against the compiled LaTeX source
`pythagorean_maa_eng.tex` (`arXiv:2506.06304v1`) up to `\end{document}`.

### Statement Discrepancies in Footnote 1 (Section 4, Figure 3)

1. **Placement of point $D$ on side $BC$ vs. $AC$ (`pythagorean_maa_eng.tex`, lines 265--276)**:
   Footnote 1 writes "place a point $D$ on side $BC$ so that $\angle ABD=\theta$, and for simplicity
   assume $AD=1$." In the accompanying diagram (`Pythagorean-Fig3.pdf`) and throughout the rest
   of Footnote 1 ($AC = AD + CD$, $\angle BDC = 2\theta$, $BC = \sin 2\theta$, $CD = \cos 2\theta$),
   $D$ instead lies strictly between $A$ and $C$ on side $AC$. Placing $D$ on side $BC$ under the
   standing hypotheses $0 < \theta < \pi / 4$, $\angle ACB = \pi / 2$, $\angle BAC = \theta$, and
   $\angle ABD = \theta$ is impossible: if $D$ lies weakly between $B$ and $C$, then
   $\angle ABD = \angle ABC = \pi / 2 - \theta$, forcing $\theta = \pi / 4$.
   - Counterexample and impossibility proofs: `Papers.arxiv_2506_06304.errata_fn1_d_not_on_bc`,
     `Papers.arxiv_2506_06304.errata_fn1_no_d_on_bc`, and the planar witness at $\theta = \pi/6$ in
     `Papers.arxiv_2506_06304.errata_fn1_planar_witness`
     (`Papers/arxiv_2506_06304/DoubleAngleAndThirdProof.lean`).
   - Repaired formalization: `Papers.arxiv_2506_06304.sin_cos_two_mul_from_fig3` places $D$
     strictly between $A$ and $C$ (`Sbtw ℝ A D C`), matching Figure 3.

2. **Equal legs $AB = AD$ vs. $BD = AD$ (`pythagorean_maa_eng.tex`, line 266)**:
   Footnote 1 states "Triangle $ABD$ is isosceles with $\angle ABD=\angle BAD=\theta$ and $AB=AD$."
   Because the equal angles are $\angle ABD = \angle BAD = \theta$, the equal sides opposite them
   are $AD$ and $BD$ (both of length $1$ in Figure 3), whereas $AB = 2\cos\theta > 1 = AD$ for
   every $0 < \theta < \pi / 4$.
   - Counterexample: `Papers.arxiv_2506_06304.errata_fn1_ab_ne_ad` and
     `Papers.arxiv_2506_06304.errata_fn1_planar_witness` prove $d(A, B) = 2\cos\theta > 1 = d(A, D)$,
     hence $d(A, B) \ne d(A, D)$, under all Figure 3 assumptions.
   - Repaired formalization: `Papers.arxiv_2506_06304.sin_cos_two_mul_from_fig3` derives
     `dist B D = dist A D` ($= 1$) and `dist A B = 2 * Real.cos θ`.

### Figure Cross-Reference Typo in the Appendix

- **Figure 6 vs. Figure 5 (`pythagorean_maa_eng.tex`, line 439)**:
  The subtraction-formula paragraph begins "As shown in Fig. 6, consider the right triangle $ABC$
  with $\angle ACB = \frac{\pi}{2}$ and $\angle ABC = \alpha$...", whereas `Pythagorean-Fig5.pdf`
  depicts this subtraction-formula construction (`Pythagorean-Fig6.pdf` depicts
  $1/\cos^2\alpha = 1 + \tan^2\alpha$). The formalization `sin_sub_from_fig5` / `cos_sub_from_fig5`
  follows Figure 5.

## Source & Attribution

- **Title**: *Trigonometric Ratios Can Prove the Pythagorean Theorem*
- **Author(s)**: Shoya Kise, Takesa Uehara, Takashi Shinzato
- **Copyright**: Copyright © 2025 Shoya Kise, Takesa Uehara, Takashi Shinzato (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06304 (`arXiv:2506.06304v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers/arxiv_2506_06304/` and the supporting prerequisite module
`PaperLib/Geometry/Euclidean/AngleBisector.lean` are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
The paper's noncircular derivations of the Pythagorean theorem (Sections 2, 3, and 5), the
angle-bisector derivation of the tangent double-angle formula (Section 4), the double-angle
formulas for sine and cosine (Footnote 1, repaired to match Figure 3; see `## Formalization Notes`), the
geometric proofs of $1/\cos^2\alpha = 1 + \tan^2\alpha$ and the sine/cosine addition and
subtraction identities (Appendix, Footnote 2), Zimba's cyclic-quadrilateral proof of
$1 = \cos^2\theta + \sin^2\theta$ (Appendix Footnote 3), and the three-part Exercise (Figure 8) are
formalized without directly invoking Mathlib's Pythagorean theorem or `sin_sq_add_cos_sq` in the
paper's reasoning chains (using Mathlib's `Real.sin`, `Real.cos`, `Real.tan`, right-triangle
trigonometric ratios, and laws of sines and cosines as background definitions and triangle
infrastructure, noting that Mathlib proves those background lemmas via inner-product geometry and
analytic trigonometry).

## Module Map

| File | Mathematical Content |
|:--- |:--- |
| `PaperLib/Geometry/Euclidean/AngleBisector.lean` | Triangle angle-bisector construction (`EuclideanGeometry.angleBisectorPoint`), segment-ratio theorem, converse, and unique existence |
| `Papers/arxiv_2506_06304.lean` | Top-level module importing all formalized sections |
| `Papers/arxiv_2506_06304/EuclideanAltitude.lean` | Section 1 equivalence (Eq. 1), Pythagoras-free right-triangle lemmas, acute altitude-foot betweenness (`lineAltitudeFoot`), planar coordinate helpers |
| `Papers/arxiv_2506_06304/FirstSecondProofs.lean` | Section 2 (First Proof via Fig. 1 and $\tan(2\theta)$, including $a = b$) and Section 3 (Second Proof via the angle-bisector theorem) |
| `Papers/arxiv_2506_06304/DoubleAngleAndThirdProof.lean` | Section 4 (Eqs. 6--7 and $\tan(2\theta)$), Footnote 1 ($\sin(2\theta)$, $\cos(2\theta)$ from Fig. 3 + formalization notes witnesses), Section 5 (area identity $\tan\theta = \sin(2\theta)/(1 + \cos(2\theta))$ and Third Proof) |
| `Papers/arxiv_2506_06304/AdditionAndZimba.lean` | Appendix Footnote 2 (Fig. 6), sine/cosine addition and subtraction laws (Figs. 4--5), Footnote 3 (Fig. 7, Zimba's Eq. 5, and $1 = \cos^2\theta + \sin^2\theta$) |
| `Papers/arxiv_2506_06304/Exercise.lean` | Exercise construction (Fig. 8) and parts (1)--(3) |
| `## Formalization Notes` | Formalized Footnote 1 statement discrepancies and Figure 5/6 cross-reference note |
