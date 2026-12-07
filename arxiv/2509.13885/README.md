# Rings with $\Delta$-quasipolarity Property (`arXiv:2509.13885v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tugce Pekacar Calci and Serhat Emirhan Soycan, *"Rings with $\Delta$-quasipolarity Property"* (`arXiv:2509.13885v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Rings with $\Delta$-quasipolarity Property*
- **Author(s)**: Tugce Pekacar Calci, Serhat Emirhan Soycan
- **Copyright**: Copyright © 2025 Tugce Pekacar Calci, Serhat Emirhan Soycan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.13885 (`arXiv:2509.13885v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standing Conventions**: All rings are associative and unital (`[Ring R]`). In Proposition 2.18(2) and Proposition 2.25, the standard ring-theoretic nontriviality assumption (`[Nontrivial R]`, i.e., $1 \neq 0$) is made explicit, since over the zero ring $R = \{0\}$, $R[X]$ and $M_n(R)$ are trivial and vacuously $\Delta$-quasipolar, and $R / J(R) = \{0\} \not\cong \mathbb{Z}_2$. In Lemma 2.17 (`Papers.arxiv_2509_13885.lemma_2_17_deltaRadical_isTwoSidedIdeal`), the redundant hypothesis $2 \in U(R)$ is omitted (together with Lemma 2.10, $2 \in \Delta(R) \cap U(R)$ forces $R$ to be the zero ring), yielding a strictly more general statement that holds on all nontrivial $\Delta$-quasipolar rings.

## Formalization Notes

- **Uniqueness of $\Delta$-spectral idempotents (Section 2, Remark 2.4, `Rings_with__Delta_-quasipolarity_Property.tex:112-130`, `arXiv:2509.13885v1`)**: Remark 2.4 asserts that the $\Delta$-spectral idempotent of a $\Delta$-quasipolar element need not be unique, exhibiting $p_1 = a = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$ and $p_2 = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ in $T_2(\mathbb{Z}_2)$. However, by Definition 2.3 (`Rings_with__Delta_-quasipolarity_Property.tex:108-110`), a $\Delta$-spectral idempotent $p$ of $a$ must lie in $\mathrm{comm}^2(a)$ and hence commute with $a$; in $T_2(\mathbb{Z}_2)$, direct multiplication gives $p_2 a = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix} \neq \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix} = a p_2$, so $p_2 \notin \mathrm{comm}(a)$ and $p_2$ is not a $\Delta$-spectral idempotent of $a$ (rather, $p_2$ is a $\Delta$-clean idempotent for $a$). More generally, over every associative unital ring $R$, any two $\Delta$-spectral idempotents $p, q$ of $a \in R$ commute and satisfy $(p - q)(1 - (p - q)^2) = 0$ with $1 - (p - q)^2 \in U(R)$, forcing $p = q$. Both the concrete counterexample in $T_2(\mathbb{Z}_2)$ (`Papers.arxiv_2509_13885.remark_2_4_counterexample`) and the general uniqueness theorem (`Papers.arxiv_2509_13885.remark_2_4_unique_deltaSpectralIdempotent`) are proved under standard Lean axioms in `Papers/arxiv_2509_13885/Basic.lean`.

## Module Map

- `Papers/arxiv_2509_13885.lean` — Root export module for `Papers.arxiv_2509_13885`.
- `Papers/arxiv_2509_13885/Basic.lean` — Definitions of $\Delta(R)$, $\mathrm{comm}(a)$, $\mathrm{comm}^2(a)$, $R^{\mathrm{qnil}}$, $\Delta$-spectral idempotents, $\Delta$-quasipolar elements and rings, and left/right annihilators; Lemma 2.1, Lemma 2.2, Definition 2.3, uniqueness repair and $T_2(\mathbb{Z}_2)$ counterexample for Remark 2.4, Example 2.5, Theorem 2.6, Corollary 2.7, Example 2.8, and Corollary 2.9.
- `Papers/arxiv_2509_13885/StructuralProperties.lean` — $2 \in \Delta(R)$ (Lemma 2.10), $M_n(\mathbb{Q})$ separation example (Example 2.11), unit conjugation invariance (Lemma 2.12), $\Delta$-spectral idempotents of units and nilpotents (Lemmas 2.13–2.14 and Corollary 2.15), existence of idempotents $p \in \mathrm{comm}^2(a)$ with $a + p \in U(R)$ (Lemma 2.16), ideal criterion for $\Delta(R)$ (Lemma 2.17), local residue characterization $R / J(R) \cong \mathbb{Z}_2$ (Proposition 2.18), annihilator inclusion (Lemma 2.19), abelian $J$-clean sufficiency (Lemma 2.20), strongly $\pi$-regular characterization (Proposition 2.21), direct products (Lemma 2.22), idempotent corners $e R e$ (Theorem 2.23), and non-vacuity witnesses (`structuralProperties_nonvacuity`).
- `Papers/arxiv_2509_13885/Constructions.lean` — Descent and ascent of $\Delta$-quasipolarity for Dorroh extensions $D(R, V)$ (Theorem 2.24), non-$\Delta$-quasipolarity of $R[X]$ and $M_n(R)$ ($n \ge 2$) (Proposition 2.25), the subring $H_{(s,t)}(R) \subseteq M_3(R)$ with its unit group, $\Delta$-radical characterization (Lemma 2.26), equivalence $H_{(s,t)}(R)$ is $\Delta$-quasipolar iff $R$ is $\Delta$-quasipolar (Theorem 2.27), and non-vacuity witnesses (`dorroh_nonvacuity`, `hstSubring_nonvacuity`).
- `PaperLib/RingTheory/DeltaRadical/{Defs,CleanHierarchy,Dorroh,Matrix}.lean` — Reusable library development of `Ring.deltaRadical`, double commutants, quasinilpotence, clean/$\Delta$-clean/uniquely clean/quasipolar hierarchies, matrix rigidity $\Delta(M_n(R)) = M_n(J(R))$, and general noncommutative Dorroh extensions `Ring.DorrohExtension`.

## Theorem Correspondence

| Source Item (`Rings_with__Delta_-quasipolarity_Property.tex`) | Lean 4 Declaration (`Papers.arxiv_2509_13885`) |
| :--- | :--- |
| Section 1: $\Delta(R)$, $\mathrm{comm}(a)$, $\mathrm{comm}^2(a)$, $R^{\mathrm{qnil}}$ | `deltaRadical`, `commutant`, `doubleCommutant`, `IsQuasinilpotent` |
| Section 2, Lemma 2.1 (properties of $\Delta(R)$) | `lemma_2_1_unit_mul_iff`, `lemma_2_1_unit_closed`, `lemma_2_1_subring`, `lemma_2_1_ideal_iff`, `lemma_2_1_pi` |
| Section 2, Lemma 2.2 ($U(R) \subseteq C(R) \implies R^{\mathrm{qnil}} \subseteq \Delta(R)$) | `lemma_2_2_quasinilpotent_subset_deltaRadical` |
| Section 2, Definition 2.3 ($\Delta$-quasipolar elements and rings) | `IsDeltaSpectralIdempotent`, `IsDeltaQuasipolarElem`, `IsDeltaQuasipolarRing`, `def_2_3_isDeltaQuasipolarElem_iff`, `def_2_3_isDeltaQuasipolarRing_iff` |
| Section 2, Remark 2.4 (uniqueness of $\Delta$-spectral idempotents; $T_2(\mathbb{Z}_2)$ check) | `remark_2_4_unique_deltaSpectralIdempotent`, `remark_2_4_counterexample` |
| Section 2, Example 2.5 (basic $\Delta$-quasipolar examples) | `example_2_5_1_mem_deltaRadical`, `example_2_5_2_jQuasipolarRing`, `example_2_5_3_neg_one_sub` |
| Section 2, Theorem 2.6 ($\Delta$-quasipolar vs. strongly $\Delta$-clean) | `theorem_2_6_stronglyDeltaClean`, `theorem_2_6_converse_abelian`, `theorem_2_6_iff_of_abelian` |
| Section 2, Corollary 2.7 (abelian TFAE) | `corollary_2_7_tfae` |
| Section 2, Example 2.8 ($T_2(\mathbb{Z}_2)$) | `example_2_8_triangular_zmod2` |
| Section 2, Corollary 2.9 | `corollary_2_9_1_uniquelyDeltaClean`, `corollary_2_9_2_uniquelyClean` |
| Section 2, Lemma 2.10 ($2 \in \Delta(R)$) | `lemma_2_10_two_mem_deltaRadical` |
| Section 2, Example 2.11 ($M_n(\mathbb{Q})$ separation) | `example_2_11_matrix_rat` |
| Section 2, Lemma 2.12 (conjugation by units) | `lemma_2_12_conj_units` |
| Section 2, Lemma 2.13 (unit spectral idempotent) | `lemma_2_13_spectralIdempotent_of_isUnit` |
| Section 2, Lemma 2.14 (nilpotent spectral idempotent) | `lemma_2_14_spectralIdempotent_of_isNilpotent`, `lemma_2_14_spectralIdempotent_of_isNilpotent_iff` |
| Section 2, Corollary 2.15 ($\mathrm{Nil}(R) \subseteq \Delta(R)$) | `corollary_2_15_nilpotent_subset_deltaRadical` |
| Section 2, Lemma 2.16 ($a + p \in U(R)$) | `lemma_2_16_exists_idempotent_add_isUnit` |
| Section 2, Lemma 2.17 (ideal criterion for $\Delta(R)$) | `lemma_2_17_deltaRadical_isTwoSidedIdeal` |
| Section 2, Proposition 2.18 ($R / J(R) \cong \mathbb{Z}_2$ equivalence) | `proposition_2_18_tfae` |
| Section 2, Lemma 2.19 (annihilator inclusion) | `leftAnnihilator`, `rightAnnihilator`, `lemma_2_19_annihilators` |
| Section 2, Lemma 2.20 (abelian $J$-clean sufficiency) | `lemma_2_20_abelian_jClean` |
| Section 2, Proposition 2.21 (strongly $\pi$-regular characterization) | `proposition_2_21_stronglyPiRegular_iff` |
| Section 2, Lemma 2.22 (direct products) | `lemma_2_22_pi_iff` |
| Section 2, Theorem 2.23 (corner rings $e R e$) | `theorem_2_23_corner`, `structuralProperties_nonvacuity` |
| Section 2, Theorem 2.24 & Claim (Dorroh extensions $D(R, V)$) | `DorrohExt`, `claim_2_24_delta_subset`, `theorem_2_24_1_descent`, `theorem_2_24_2_ascent`, `dorroh_nonvacuity` |
| Section 2, Proposition 2.25 ($R[X]$ and $M_n(R)$, $n \ge 2$) | `proposition_2_25_1_polynomial`, `proposition_2_25_2_matrix` |
| Section 2, Definition of $H_{(s,t)}(R)$ & Lemma 2.26 ($\Delta(H_{(s,t)}(R))$) | `hstSubring`, `mem_hstSubring_iff`, `hstMk`, `isUnit_hstSubring_iff`, `lemma_2_26_mem_deltaRadical_hstSubring_iff` |
| Section 2, Theorem 2.27 ($H_{(s,t)}(R)$ $\Delta$-quasipolar iff $R$ is) | `theorem_2_27_isDeltaQuasipolarRing_hstSubring_iff`, `hstSubring_nonvacuity` |
