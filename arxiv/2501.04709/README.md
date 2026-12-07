# Hyperrigidity III (`arXiv:2501.04709`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Paweł Pietrzycki, Marcel Scherer, and Jan Stochel, *"Hyperrigidity III"* (`arXiv:2501.04709`), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

This formalization covers the entire mathematical content of `main.tex` (Sections 1 and 2):

1. **Hyperrigidity and the Unique Extension Property (Definition 1.1)**:
   - `Papers.arxiv_2501_04709.IsHyperrigid`: hyperrigidity of a nonempty subset $G$ of a unital $C^*$-algebra $\mathscr{A}$ relative to $\mathscr{A}$, defined via norm convergence $\lim_{k\to\infty}\|\Phi_k(\pi(g)) - \pi(g)\| = 0$ for every faithful representation $\pi : \mathscr{A} \to \boldsymbol{B}(\mathcal{H})$ and every sequence of unital completely positive (UCP) maps $\Phi_k : \boldsymbol{B}(\mathcal{H}) \to \boldsymbol{B}(\mathcal{H})$.
   - `Papers.arxiv_2501_04709.HasUniqueExtensionProperty`: Arveson's unique extension property for $\pi|_G$, together with cyclic GNS compression across arbitrary Hilbert space universes (`forall_hasUniqueExtensionProperty_iff_universe`) and from non-separable to separable Hilbert spaces when $\mathscr{A}$ is separable (`hasUniqueExtensionProperty_of_forall_separable_type_u`).

2. **Arveson's and Kleski's Characterizations (Theorem 1.2, `\label{murzeqiv}\label{arahc}`)**:
   - `Papers.arxiv_2501_04709.isHyperrigid_tfae` and `Papers.arxiv_2501_04709.isHyperrigid_iff_uniqueExtensionProperty`: equivalence of (i) hyperrigidity, (ii) norm convergence for sequences of UCP maps $\Phi_n : \mathscr{A} \to \boldsymbol{B}(\mathcal{H})$ for every representation $\pi$, and (iii) the unique extension property for every $\pi$.
   - `Papers.arxiv_2501_04709.isHyperrigid_tfae_of_separable` and `Papers.arxiv_2501_04709.isHyperrigid_tfae_of_separable_hilbert`: when $\mathscr{A}$ is separable, equivalence of (i)–(iv), where (iv) is weak-operator convergence on $G$ implying strong-operator convergence on $\mathscr{A}$ for sequences of UCP maps $\Phi_n : \mathscr{A} \to \boldsymbol{B}(\mathcal{H})$, independent of whether the Hilbert spaces $\mathcal{H}$ are separable.

3. **Hyperrigidity via Representations (Section 2, Theorem 2.1)**:
   - `Papers.arxiv_2501_04709.isHyperrigid_iff_forall_rep_tendsto_sot_of_tendsto_wot`, `Papers.arxiv_2501_04709.IsHyperrigid.forall_rep_tendsto_sot_of_tendsto_wot`, and `Papers.arxiv_2501_04709.isHyperrigid_tfae_representations`: when $\mathscr{A}$ is a unital separable $C^*$-algebra and $G \subseteq \mathscr{A}$ is nonempty, $G$ is hyperrigid if and only if for every complex Hilbert space $\mathcal{H}$ and all unital $\star$-representations $\pi, \pi_n : \mathscr{A} \to \boldsymbol{B}(\mathcal{H})$ ($n \in \mathbb{N}$), weak-operator convergence $(\mathrm{wot})\lim_{n\to\infty}\pi_n(g) = \pi(g)$ for all $g \in G$ implies strong-operator convergence $(\mathrm{sot})\lim_{n\to\infty}\pi_n(a) = \pi(a)$ for all $a \in \mathscr{A}$.

## Module Map

| Source Location (`main.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1, Definition 1.1 & Theorem 1.2 (`\label{murzeqiv}\label{arahc}`) | [Defs.lean](Papers/arxiv_2501_04709/Defs.lean) | `IsHyperrigid`, `HasUniqueExtensionProperty`, `hasUniqueExtensionProperty_of_forall_type_u`, `hasUniqueExtensionProperty_of_forall_separable_type_u`, `forall_hasUniqueExtensionProperty_iff_universe` |
| Section 1, Theorem 1.2 (i)–(iii) | [ArvesonTheorem.lean](Papers/arxiv_2501_04709/ArvesonTheorem.lean) | `isHyperrigid_tfae`, `isHyperrigid_iff_uniqueExtensionProperty`, `IsHyperrigid.hasUniqueExtensionProperty`, `isHyperrigid_univ`, `not_isHyperrigid_singleton_one` |
| Section 1, Theorem 1.2 (i)–(iv) | [KleskiTheorem.lean](Papers/arxiv_2501_04709/KleskiTheorem.lean) | `IsHyperrigid.forall_ucp_tendsto_sot_of_tendsto_wot`, `isHyperrigid_tfae_of_separable`, `isHyperrigid_tfae_of_separable_hilbert` |
| Section 2, Hilbert-space & shift preliminaries | [SeparableHilbertShift.lean](Papers/arxiv_2501_04709/SeparableHilbertShift.lean) | `exists_linearIsometryEquiv_of_separable_infiniteDim`, `exists_faithful_rep_separable_infiniteDim`, `unilateralShift`, `tendsto_unilateralShift_adjoint_pow`, `commute_one_sub_unilateralShift_proj_ampliation` |
| Section 2, Direct-sum shift & representation sequence | [DirectSumShift.lean](Papers/arxiv_2501_04709/DirectSumShift.lean) | `headShift`, `headProj`, `tendsto_adjoint_headShift_pow`, `shiftRepApprox`, `shiftRepLimit`, `tendsto_wot_shiftRepApprox` |
| Section 2, Theorem 2.1 | [HyperrigidityViaReps.lean](Papers/arxiv_2501_04709/HyperrigidityViaReps.lean) | `IsHyperrigid.forall_rep_tendsto_sot_of_tendsto_wot`, `isHyperrigid_iff_forall_rep_tendsto_sot_of_tendsto_wot`, `isHyperrigid_tfae_representations` |
| Root module | [../arxiv-2501.04709.lean](Papers/arxiv_2501_04709/) | Public re-exports of all modules above |

## Source & Attribution

- **Title**: *Hyperrigidity III*
- **Author(s)**: Paweł Pietrzycki, Marcel Scherer, Jan Stochel
- **Copyright**: Copyright © 2026 Paweł Pietrzycki, Marcel Scherer, Jan Stochel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04709 (`arXiv:2501.04709v2`); arXiv math.OA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
