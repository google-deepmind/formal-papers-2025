# Sums of Laurent Series with Bounded Partial Quotients

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Gayfulin and Erez Nesharim, *"Sums of Laurent series with bounded partial quotients"* (`arXiv:2511.11832v2`, DOI `10.2140/cnt.2026.15.9`, *Combinatorial Number Theory* 15 (2026), 9–20).

## Source & Attribution

- **Title**: *Sums of Laurent series with bounded partial quotients*
- **Author(s)**: Dmitry Gayfulin, Erez Nesharim
- **Copyright**: Copyright © 2026 Dmitry Gayfulin, Erez Nesharim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11832 (`arXiv:2511.11832v2`); DOI: https://doi.org/10.2140/cnt.2026.15.9; Comb. Number Th. 15 (2026) 9-20
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Source Notes

All definitions, lemmas, claims, propositions, and theorems proved in `arXiv:2511.11832v2` (Sections 1–4) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- The Section 1 real partial-quotient sets $F(k)$, $S(k)$, $G$, and $G'$ (`realPartialQuot`, `realFSet`, `realSSet`, `realGSet`, `realGPrimeSet`) and the open problem $G' + G' = \mathbb{R}$ (`realGPrime_sumset_problem`) are formalized as definitions; `realGPrime_sumset_problem` is not assumed anywhere.
- In Section 1 (`shulga_analogue.tex:258`), the displayed formula for $\mathcal{G}'$ contains a minor typographical slip ($\alpha \in \mathbb{R}$ where the surrounding prose and Theorem 4 specify Laurent series $\alpha \in \mathbb{K}((t^{-1}))$); `laurentGPrimeSet` follows the mathematical meaning on `LaurentSeries K`.
- Expository real-number background results cited from earlier works in Sections 1 and 4 (Hall, Astels, Cusick, Shulga, and Gayfulin–Nesharim, including the real Shulga algorithm recall Definition 6 and Theorem 7) are background context not proved in `arXiv:2511.11832v2` and are not reproved or axiomatized here.

## Module Structure

- [`Papers/arxiv_2511_11832.lean`](Papers/arxiv_2511_11832/) (`Papers.arxiv_2511_11832`): Top-level module re-exporting all formalization modules for this paper.
- [`Papers/arxiv_2511_11832/Defs.lean`](Papers/arxiv_2511_11832/Defs.lean):
  - Section 1 & Section 2 definitions: partial-quotient degree functional $d_n(\alpha) = \deg a_n(\alpha)$ (`laurentPartialQuotDeg`), Laurent-series sets $\mathcal{F}(k)$, $\mathcal{S}(k)$, $\mathcal{G}$, and $\mathcal{G}'$ (`laurentFSet`, `laurentSSet`, `laurentGSet`, `laurentGPrimeSet`), inclusion $\mathcal{G}' \subseteq \mathcal{G}$ (`laurentGPrimeSet_subset_laurentGSet`), real counterparts $F(k)$, $S(k)$, $G$, and $G'$ (`realPartialQuot`, `realFSet`, `realSSet`, `realGSet`, `realGPrimeSet`), and the open problem $G' + G' = \mathbb{R}$ (`realGPrime_sumset_problem`).
  - Section 2 Hankel-determinant characterization of $\mathcal{F}(k)$ and $\mathcal{F}(1)$ (`mem_laurentFSet_iff_hankelDet`, `mem_laurentFSet_one_iff_hankelDet`).
- [`Papers/arxiv_2511_11832/Hall.lean`](Papers/arxiv_2511_11832/Hall.lean):
  - Section 3 multivariate Hankel polynomial decompositions in arbitrary characteristic (`hankel_inspection`) and in characteristic $2$ (`hankel_inspection_charTwo`).
  - Section 3 Laurent-series Hall theorem: $\mathcal{F}(1) + \mathcal{F}(1) = \mathbb{K}((t^{-1}))$ when $\mathbb{K} \not\cong \mathbb{F}_2$ (`hall_laurent_of_not_iso_zmodTwo`), $t^{-1} \notin \mathcal{F}(1) + \mathcal{F}(1)$ when $\mathbb{K} \cong \mathbb{F}_2$ (`tInv_not_mem_laurentFSet_one_add_self`, `not_hall_laurent_one_zmodTwo`), $\mathcal{F}(2) + \mathcal{F}(1) = \mathbb{K}((t^{-1}))$ when $\mathbb{K} \cong \mathbb{F}_2$ (`hall_laurent_two_one_zmodTwo`), and non-vacuity witnesses on $\mathbb{Q}$ and $\mathrm{ZMod}\ 2$.
- [`Papers/arxiv_2511_11832/ShulgaAlgorithmDefs.lean`](Papers/arxiv_2511_11832/ShulgaAlgorithmDefs.lean):
  - Section 4 Laurent-series analogue of Shulga's algorithm (`shulgaLaurentStepSeq`, `shulgaLaurentBSeq`, `shulgaLaurentCSeq`, `IsShulgaBIndex`, `IsShulgaCIndex`, `shulgaLaurentB`, `shulgaLaurentC`, `IsShulgaStopEven`, `IsShulgaStopOdd`, `shulgaLaurentBeta`, `shulgaLaurentGamma`) and stopping-case characterizations.
- [`Papers/arxiv_2511_11832/ShulgaAlgorithmClaim.lean`](Papers/arxiv_2511_11832/ShulgaAlgorithmClaim.lean):
  - Section 4 core strong-induction invariant (`shulgaLaurent_claim`) establishing well-definedness, denominator-degree separation, and best-approximation bounds at each step.
- [`Papers/arxiv_2511_11832/ShulgaAlgorithm.lean`](Papers/arxiv_2511_11832/ShulgaAlgorithm.lean):
  - Section 4 main algorithm theorem (`shulgaLaurent_prop`, plus `shulgaLaurent_isCfIndex_of_BIndex`, `shulgaLaurent_isCfIndex_of_CIndex`, and `shulgaLaurent_prop_finite_witness`): $\alpha = \beta + \gamma$, best-approximation identities for $b_i$ and $c_i$, strict degree separation ($\deg c_1 \ge 2\deg b_1 + 1$, $\deg b_n \ge \deg c_{n-1} + 2$, $\deg c_n \ge \deg b_n + 2$), and finite termination in at most $\deg(q)/2$ steps for rational functions $\alpha = p/q \in \mathbb{K}(t)$.
- [`Papers/arxiv_2511_11832/MainResults.lean`](Papers/arxiv_2511_11832/MainResults.lean):
  - Section 1 sumset theorems: $\mathcal{G}' + \mathcal{G}' = \mathbb{K}((t^{-1}))$ (`laurentGPrimeSet_add_self`), $\mathcal{G} + \mathcal{G} = \mathbb{K}((t^{-1}))$ (`laurentGSet_add_self`), and $\mathcal{S}(k) + \mathcal{S}(m) \supseteq \{\alpha \in \mathbb{K}((t^{-1})) : \alpha_n = 0 \text{ for all } 1 \le n < \max\{k, (m - 1)/2\}\}$ (`subset_laurentSSet_add_laurentSSet`).
  - Section 4 optimality proposition (`shulgaLaurent_optimal_example`, `shulgaLaurent_optimal_example_sharpness`): for $\beta = [0; t, t^5, t^9, \dots]$ and $\gamma = [0; t^3, t^7, t^{11}, \dots]$, Shulga's Laurent-series algorithm applied to $\alpha = \beta + \gamma$ recovers $\beta$ and $\gamma$ and attains equality in all degree separation bounds.

### Supporting Library Modules

- [`PaperLib/RingTheory/LaurentSeries/Legendre.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/LaurentSeries/Legendre.lean): Valid continued-fraction indices, expansion length, exact convergent error identities, best rational approximation lower bounds, and Legendre's theorem in $\mathbb{K}((t^{-1}))$.
- [`PaperLib/RingTheory/LaurentSeries/Hankel.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/LaurentSeries/Hankel.lean): Hankel matrices and determinants, last-entry Laplace expansion, characteristic-$2$ off-corner cancellation, and the Hankel–continued-fraction nonvanishing criterion.

## Formalization Notes

None.
