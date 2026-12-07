# Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal*
by Matthias Gehnen, Kübra Güven, and Moritz Stocker (`arXiv:2509.19914`). Every definition,
algorithm, fact, lemma, and theorem in the compiled paper (`main.tex`) is proved without `sorry`
under standard Lean axioms.

## Source & Attribution

- **Title**: *Stealing From the Dragon's Hoard: Online Unbounded Knapsack With Removal*
- **Author(s)**: Matthias Gehnen, Kübra Güven, Moritz Stocker
- **Copyright**: Copyright © 2025 Matthias Gehnen, Kübra Güven, Moritz Stocker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19914 (`arXiv:2509.19914`); DOI: https://doi.org/10.4230/LIPICS.STACS.2026.43
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2509_19914` and are exported by
`Papers/arxiv_2509_19914.lean`:

- `Papers/arxiv_2509_19914/Defs.lean`: items (`Item`), cumulative weight/value and `fill`,
  valid multiset solutions (`IsValidSolution`), optimal offline gain (`optValue` and attainment
  `exists_optSolution`), deterministic and randomized online algorithms (`DetAlg`, `RandAlg`),
  strict/non-strict competitiveness, competitive ratios in `ℝ≥0∞`, and Lemma 1.
- `Papers/arxiv_2509_19914/Sylvester.lean`: Sylvester's sequence `a_n`, partial sums `S_N`,
  approximations `T_N`, infinite constant `S_∞ = ∑_{n=1}^∞ (a_n - 1)⁻¹`, Lemmas 5 and 6,
  convergence `S_N, T_N → S_∞`, and the numerical bounds `1.69102 < S_∞ < 1.69104`.
- `Papers/arxiv_2509_19914/ProportionalDet.lean`: Algorithm 1 (`Simple`), the `3 / 2` upper bound
  (Lemma 2), and the matching `3 / 2` deterministic lower bound (Lemma 3).
- `Papers/arxiv_2509_19914/RandChoice.lean`: weight categories `G, S, M, L`, deterministic
  strategies `A₁` and `A₂`, Algorithm 2 (`RandChoice`), and execution invariants.
- `Papers/arxiv_2509_19914/ProportionalRand.lean`: Yao's principle (Fact), the `6 / 5`
  randomized lower bound (Lemma 4), the `4 / 3` upper bound for `RandChoice` (Theorem 1), and a
  proportional non-vacuity witness.
- `Papers/arxiv_2509_19914/General.lean`: Algorithm 3 (`Focus`), the proportional `3 / 2` remark,
  the densest-item bound (Lemma 7), the `S_∞ < 1.69104` upper bound (Theorem 2), the matching
  strict and non-strict deterministic lower bound `S_∞` (Theorem 3), and a general non-vacuity
  witness.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2509_19914` |
| :--- | :--- |
| Preliminaries (`main.tex:166-188`) | `Item`, `Item.density`, `Item.maxCopies`, `Item.cumValue`, `Item.cumWeight`, `Item.fill`, `IsValidSolution`, `optValue`, `exists_optSolution`, `DetAlg`, `RandAlg` |
| Lemma 1 (`lemma:multiplicity`, `main.tex:191-199`) | `mul_floor_inv_eq_div`, `mul_floor_inv_ge`, `div_inv_floor_inv_ge` |
| Algorithm 1 (`alg:detalg`, `main.tex:211-227`) | `simpleStep`, `simpleAlg` |
| Lemma 2 (`lemma:propupper`, `main.tex:229-237`) | `simpleAlg_isPropCompetitive`, `simpleAlg_propCompetitiveRatio_le` |
| Lemma 3 (`lemma:proplower`, `main.tex:241-258`) | `prop_det_lower_bound`, `prop_det_competitiveRatio_ge`, `simpleAlg_propCompetitiveRatio_eq` |
| Fact: Yao's Principle (`fact:yao`, `main.tex:265-270`) | `yao_principle` |
| Lemma 4 (`lemma:proprandlower`, `main.tex:274-286`) | `prop_rand_lower_bound`, `prop_rand_competitiveRatio_ge`, `gen_rand_lower_bound` |
| Algorithm 2 (`alg:proprandalg`, `main.tex:340-402`) | `isGood`, `isSmall`, `isMedium`, `isLarge`, `randChoiceA1`, `randChoiceA2`, `randChoiceAlg` |
| Theorem 1 (`thm:proprandupper`, `main.tex:315-334`) | `randChoiceAlg_isPropCompetitive`, `randChoiceAlg_propCompetitiveRatio_le` |
| Algorithm 3 (`alg:genalg`, `main.tex:416-429`) & Remark (`main.tex:414`) | `focusStep`, `focusAlg`, `focusAlg_isPropCompetitive` |
| Sylvester's sequence (`eq:defsylvester`, `main.tex:432-434`) & Lemma 5 (`lemma:sylvester`, `main.tex:437-445`) | `sylvester`, `sylvester_eq_one_add_prod`, `sylvester_succ`, `inv_sylvester_sub_one_eq` |
| Series `S_N`, `T_N`, `S_∞` (`main.tex:447-455`) & Lemma 6 (`lemma:properties`, `main.tex:456-491`) | `sylvesterPartialSum`, `sylvesterApprox`, `sylvesterSeries`, `tendsto_sylvesterPartialSum`, `tendsto_sylvesterApprox`, `sylvesterApprox_prop_one`, `sylvesterApprox_prop_two` |
| Lemma 7 (`lemma:densestitem`, `main.tex:495-507`) | `focusAlg_ge_of_densest` |
| Theorem 2 (`thm:genupper`, `main.tex:509-555`) | `focusAlg_bound_sylvesterApprox`, `focusAlg_isCompetitive`, `focusAlg_isCompetitive_and_lt`, `focusAlg_competitiveRatio_le`, `sylvesterSeries_lt`, `focusAlg_rand_isCompetitive` |
| Theorem 3 (`thm:genlower`, `main.tex:559-581`) & Remark (`main.tex:183`) | `gen_det_lower_bound`, `gen_det_lower_bound_nonStrict`, `gen_det_competitiveRatio_ge`, `focusAlg_competitiveRatio_eq` |

## Modeling Conventions

- **Online algorithm model**: A deterministic online algorithm (`DetAlg`) maintains a multiset
  knapsack `S` and takes a history-dependent step function `step hist S x` satisfying
  `∃ k, step hist S x ≤ S + replicate k x` and `totalWeight S ≤ 1 → totalWeight (step hist S x) ≤ 1`.
  This captures arbitrary internal memory while faithfully forbidding the resurrection of
  previously removed items.
- **Randomized algorithms**: Following the oblivious-adversary model, `RandAlg := PMF DetAlg` is
  a countably supported distribution over deterministic online algorithms, reusing
  `Cslib.Probability.PMF.uniformOfFintype` and `Cslib.Probability.PMF.tsum_map_mul`.
- **Competitive ratios**: Strict competitiveness is stated both as a predicate (`IsCompetitive`,
  `IsPropCompetitive`) and via the infimum in `ℝ≥0∞` (`competitiveRatio`, `propCompetitiveRatio`),
  so non-competitive algorithms naturally receive competitive ratio `∞`.
- **Yao's principle**: `yao_principle` states the maximization form for any finite-support
  distribution `ν` with strictly positive expected optimal value (`0 < ∑ i, (ν i).toReal * opt (inst i)`).
