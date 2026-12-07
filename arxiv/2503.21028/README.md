# A characterization of the distances between Pisot numbers generating the same number field (`arXiv:2503.21028v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. J. Bertin and T. Zaïmi, *A characterization of the distances between Pisot numbers generating the same number field* (`arXiv:2503.21028v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.

## Formalization Notes

Source file: `main.tex` (`arXiv:2503.21028v1`, M. J. Bertin and T. Zaïmi, *A characterization of the distances between Pisot numbers generating the same number field*).

All main results of the paper (Theorem 1 and Corollaries 1–4) hold as stated and are formalized unconditionally under standard Lean axioms. The single discrepancy recorded below occurs in the concluding Remark of Section 2.

### 1. Factor of $2$ in the Concluding Remark (`main.tex:543–556`)

#### Note

In the concluding Remark (`main.tex`, lines 543–556):

1. Letting $\varepsilon \to 1^-$ in the bounds $\min \wp_K \le 2c$ and $\max C_K \le 2c$, where
   $$c = \frac{2^t \sqrt{|\Delta_K|} \rho_1 \cdots \rho_{s+t}}{\pi^t \varepsilon^{d-1}} = \frac{B_K}{\varepsilon^{d-1}}$$
   is defined in Equation (4) (`main.tex:353–356`), yields the limiting upper bound
   $$2 B_K = \frac{2^{t+1} \sqrt{|\Delta_K|} \rho_1 \cdots \rho_{s+t}}{\pi^t}$$
   rather than $B_K$ (`main.tex:545–550`).
2. For a real quadratic field $K = \mathbb{Q}(\sqrt{m})$ with square-free $m \equiv 2, 3 \pmod 4$ and $(\omega_1, \omega_2, \rho_1, \rho_2) = (1, \sqrt{m}, 1 + \sqrt{m}, \sqrt{m})$, the discriminant is $\Delta_K = 4m$, so $\sqrt{|\Delta_K|} = 2\sqrt{m}$. Hence
   $$B_K := \sqrt{|\Delta_K|} \rho_1 \rho_2 = (2\sqrt{m})(1 + \sqrt{m})\sqrt{m} = 2m(1 + \sqrt{m}),$$
   rather than the displayed value $4m(1 + \sqrt{m})$ (`main.tex:555–556`), which is instead $2 B_K$.

#### Lean 4 Counterexample

All statements below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Standing-hypothesis witness ($m = 2$, $K = \mathbb{Q}(\sqrt{2})$)**:
  - `Papers.arxiv_2503_21028.finrank_realQuadraticTwo`: $[\mathbb{Q}(\sqrt{2}) : \mathbb{Q}] = 2$.
  - `Papers.arxiv_2503_21028.discr_realQuadraticTwo`: $\Delta_{\mathbb{Q}(\sqrt{2})} = 8$.
  - `Papers.arxiv_2503_21028.isParallelepipedBound_realQuadraticTwo`: $(\rho_1, \rho_2) = (1 + \sqrt{2}, \sqrt{2})$ is a valid fundamental-parallelepiped box bound for the $\mathbb{Z}$-basis $(1, \sqrt{2})$ of $\mathcal{O}_{\mathbb{Q}(\sqrt{2})}$.
  - `Papers.arxiv_2503_21028.one_add_sqrt_two_mem_pisotSet`: $1 + \sqrt{2} \in \wp_{\mathbb{Q}(\sqrt{2})}$.
- **Formal refutation of the literal identity at $m = 2$**:
  - `Papers.arxiv_2503_21028.remarkBound_realQuadraticTwo_ne_four_mul`: $B_{\mathbb{Q}(\sqrt{2})} \neq 4 \cdot 2 \cdot (1 + \sqrt{2})$.
- **Sharp evaluations and amended bounds**:
  - `Papers.arxiv_2503_21028.remarkBound_realQuadraticTwo_eq`: $B_{\mathbb{Q}(\sqrt{2})} = 2 \cdot 2 \cdot (1 + \sqrt{2})$.
  - `Papers.arxiv_2503_21028.two_mul_remarkBound_realQuadraticTwo_eq`: $2 B_{\mathbb{Q}(\sqrt{2})} = 4 \cdot 2 \cdot (1 + \sqrt{2})$.
  - `Papers.arxiv_2503_21028.pisotSeq_zero_le_two_mul_remarkBound` and `Papers.arxiv_2503_21028.sInf_pisotSet_le_two_mul_remarkBound`: $\min \wp_K \le 2 B_K$.
  - `Papers.arxiv_2503_21028.le_two_mul_remarkBound_of_mem_consecutivePisotDiffs` and `Papers.arxiv_2503_21028.sSup_consecutivePisotDiffs_le_two_mul_remarkBound`: $\max C_K \le 2 B_K$.

## Source & Attribution

- **Title**: *A characterization of the distances between Pisot numbers generating the same number field*
- **Author(s)**: M. J. Bertin, T. Zaïmi
- **Copyright**: Copyright © 2025 M. J. Bertin, T. Zaïmi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21028 (`arXiv:2503.21028v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Content

Let $K$ be a real algebraic number field equipped with a distinguished real embedding $\sigma_1 : K \hookrightarrow \mathbb{R}$, with $s$ real places, $t$ complex places, degree $d = s + 2t$, and ring of integers $\mathcal{O}_K$. The set $\wp_K$ consists of all Pisot numbers $\theta \in K$ (embedded via $\sigma_1$) satisfying $K = \mathbb{Q}(\theta)$.

Using Minkowski's convex body theorem in the mixed Euclidean space $\mathbb{R}^s \times \mathbb{C}^t$ (`NumberField.mixedSpace K`), the paper establishes a uniform simultaneous inhomogeneous approximation theorem (Theorem 1) and deduces:

1. **Corollary 1 & Abstract characterization**: $E_K = D_K$, and $\wp_K - \wp_K$ consists precisely of the algebraic integers $\beta \in \mathcal{O}_K$ whose images under all embeddings other than $\sigma_1$ have modulus strictly less than $2$; every element of $E_K$ admits infinitely many representations as a difference of two elements of $\wp_K$, and in particular $1 \in D_K$.
2. **Corollary 2**: For $d \ge 2$, the non-identity conjugate tuples $(\sigma_2(\theta), \dots, \sigma_{s+t}(\theta))$ for $\theta \in \wp_K$ are dense in the closed unit polydisc $[-1, 1]^{s-1} \times \{z \in \mathbb{C} \mid |z| \le 1\}^t$.
3. **Corollary 3**: The set $C_K$ of consecutive gaps $\theta_{n+1} - \theta_n$ of $\wp_K$ is finite and satisfies $\mathrm{card}(C_K) \ge 2^{s+t-1}$ (and $\mathrm{card}(C_K) \ge 2^{d-1}$ when $K$ is totally real).
4. **Corollary 4**: For every $\epsilon \in (0, 1]$, the set $\wp_K^{(\epsilon)}$ of $\epsilon$-Pisot numbers generating $K$ is relatively dense in $[1, \infty)$ (and $2c$-dense in $(0, \infty)$ when $d \ge 2$).
5. **Concluding Remark**: Explicit upper bounds on $\min \wp_K$ and $\max C_K$ in terms of $c$ and $B_K$, together with a concrete instantiation on $K = \mathbb{Q}(\sqrt{2})$ witnessing a factor-of-$2$ discrepancy in the Remark's passage $\varepsilon \to 1^-$ and $\mathbb{Q}(\sqrt{m})$ evaluation (detailed in `## Formalization Notes`).

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2503_21028` and are exported via [`Papers/arxiv_2503_21028.lean`](Papers/arxiv_2503_21028/).

| Module | Contents |
| --- | --- |
| [`Basic.lean`](Papers/arxiv_2503_21028/Basic.lean) | `realPlace`, interval uniform discreteness (`IsRhoDiscrete`) and relative density (`IsRhoDenseIn`, `IsRelativelyDenseIn`), `pisotSet` ($\wp_K$), `epsPisotSet` ($\wp_K^{(\epsilon)}$), `pisotDiffCandidates` ($E_K$), `NonIdMixedSpace`, `nonIdMixedEmbedding`, `nonIdUnitPolydisc`, minimum gap $2^{1-d}$ (`pisotSet_gap_ge`), local finiteness, and degree-$1$ / $\mathbb{Q}$ evaluations. |
| [`MinkowskiApprox.lean`](Papers/arxiv_2503_21028/MinkowskiApprox.lean) | Covolume $\operatorname{vol}(\Lambda) = \sqrt{|\Delta_K|} / 2^t$ (`covolume_integerLattice_eq`), `IsParallelepipedBound`, decomposition $V \subseteq \Lambda + \text{\ss}$ (Eq. (3)), constants `basisMinkowskiConst` (Eq. (4)) and `remarkBound` ($B_K$), compact symmetric body `minkowskiCompactBody`, and **Theorem 1** (`theorem_one_of_parallelepipedBound`, `theorem_one`). |
| [`PisotEnumeration.lean`](Papers/arxiv_2503_21028/PisotEnumeration.lean) | Infinitude of $\wp_K$ (`pisotSet_infinite`), strictly increasing enumeration `pisotSeq` ($\theta_n$) and order isomorphism `pisotOrderIso`, `pisotDiffSet` ($D_K$), `consecutivePisotDiffs` ($C_K$), pointwise identities $(\wp_K - \wp_K) \cap (0, \infty) = D_K$ and $\wp_K - \wp_K = (-D_K) \cup \{0\} \cup D_K$, Equation (1) ($D_K \subseteq E_K$), and rational / degree-$1$ evaluations. |
| [`DifferenceCharacterization.lean`](Papers/arxiv_2503_21028/DifferenceCharacterization.lean) | **Corollary 1** (`corollary_one`), Abstract full difference characterization (`pisotSet_sub_pisotSet_characterization`), `one_mem_pisotDiffSet`, infinitely many representations (`infinite_pisotSet_representations_of_mem_candidates`), **Corollary 4** (`epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound`, `epsPisotSet_rat_isRhoDenseIn`, `corollary_four`, `pisotSet_isRelativelyDenseIn`), `consecutivePisotDiffs_finite`, and Remark upper bounds (`pisotSeq_zero_le_two_mul_basisMinkowskiConst`, `le_two_mul_basisMinkowskiConst_of_mem_consecutivePisotDiffs`, `pisotSeq_zero_le_two_mul_remarkBound`, `sInf_pisotSet_le_two_mul_remarkBound`, `le_two_mul_remarkBound_of_mem_consecutivePisotDiffs`, `sSup_consecutivePisotDiffs_le_two_mul_remarkBound`). |
| [`DensityAndConsecutive.lean`](Papers/arxiv_2503_21028/DensityAndConsecutive.lean) | **Corollary 2** (`exists_strictMono_tendsto_nonIdMixedEmbedding`, `nonIdUnitPolydisc_subset_closure_pisotSet`, `corollary_two`), sign-opposition via Equation (5) (`exists_consecutivePisotDiff_opposite_sign`), and **Corollary 3** (`corollary_three`, `corollary_three_totallyReal`). |
| [`RemarkExamples.lean`](Papers/arxiv_2503_21028/RemarkExamples.lean) | Concrete real quadratic field `RealQuadraticTwo` ($\mathbb{Q}(\sqrt{2})$), degree/discriminant/signature (`finrank_realQuadraticTwo`, `discr_realQuadraticTwo`, `nrRealPlaces_realQuadraticTwo`, `nrComplexPlaces_realQuadraticTwo`), integral basis `realQuadraticTwoBasis`, verified parallelepiped bounds `isParallelepipedBound_realQuadraticTwo`, silver-ratio Pisot witness `one_add_sqrt_two_mem_pisotSet`, exact evaluation `remarkBound_realQuadraticTwo_eq`, amended identity `two_mul_remarkBound_realQuadraticTwo_eq`, and disproof `remarkBound_realQuadraticTwo_ne_four_mul`. |

## Key Paper-to-Lean Correspondence

| Paper Result (`main.tex`, `arXiv:2503.21028v1`) | Lean Declaration (`Papers.arxiv_2503_21028.*`) |
| --- | --- |
| Section 1, uniform discreteness ($\theta' - \theta \ge 2^{1-d}$) | `pisotSet_gap_ge`, `pisotSet_isRhoDiscrete`, `pisotSet_isUniformlyDiscreteSet` |
| Section 1, $(\wp_K - \wp_K) \cap (0, \infty) = D_K$, $\wp_K - \wp_K = (-D_K) \cup \{0\} \cup D_K$, Eq. (1) $D_K \subseteq E_K$ | `pisotSet_sub_pisotSet_inter_Ioi`, `pisotSet_sub_pisotSet_eq`, `pisotDiffSet_subset_candidates` |
| Section 1, rational case ($\wp_{\mathbb{Q}}$, $\wp_{\mathbb{Q}} - \wp_{\mathbb{Q}}$, $D_{\mathbb{Q}}$, $E_{\mathbb{Q}}$, $C_{\mathbb{Q}}$) | `pisotSet_rat`, `pisotSet_sub_pisotSet_rat`, `pisotDiffSet_rat`, `pisotDiffCandidates_rat`, `consecutivePisotDiffs_rat` |
| Theorem 1 (Eqs. (2)–(4)) | `covolume_integerLattice_eq`, `mixedSpace_mem_lattice_add_parallelepipedBox`, `theorem_one_of_parallelepipedBound`, `theorem_one` |
| Corollary 1 ($E_K = D_K$) & infinitely many representations | `corollary_one`, `one_mem_pisotDiffSet`, `infinite_pisotSet_representations_of_mem_candidates` |
| Abstract characterization of $\wp_K - \wp_K$ | `pisotSet_sub_pisotSet_characterization` |
| Corollary 2 (density in closed unit polydisc) | `nonIdUnitPolydisc_subset_closure_pisotSet`, `corollary_two` |
| Corollary 3 ($\operatorname{card}(C_K) \ge 2^{s+t-1}$, Eq. (5)) | `consecutivePisotDiffs_finite`, `exists_consecutivePisotDiff_opposite_sign`, `corollary_three`, `corollary_three_totallyReal` |
| Corollary 4 (relative density of $\wp_K^{(\epsilon)}$) | `epsPisotSet_isRhoDenseIn_Ioi_of_parallelepipedBound`, `epsPisotSet_rat_isRhoDenseIn`, `corollary_four`, `pisotSet_isRelativelyDenseIn` |
| Section 2, Remark upper bounds & $\mathbb{Q}(\sqrt{2})$ instantiation | `pisotSeq_zero_le_two_mul_basisMinkowskiConst`, `le_two_mul_basisMinkowskiConst_of_mem_consecutivePisotDiffs`, `pisotSeq_zero_le_two_mul_remarkBound`, `sSup_consecutivePisotDiffs_le_two_mul_remarkBound`, `remarkBound_realQuadraticTwo_eq`, `two_mul_remarkBound_realQuadraticTwo_eq`, `remarkBound_realQuadraticTwo_ne_four_mul` |
