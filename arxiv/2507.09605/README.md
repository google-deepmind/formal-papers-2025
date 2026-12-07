# A Bound for Plany Kakeya Sets in $\mathbb{F}_q^4$ Using the Planebrush Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Izabella Łaba, Mukul Rai Choudhuri, and Joshua Zahl, *"A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method"*, `arXiv:2507.09605` (staged source `2025-07-12-planebrush.tex`, `Publication Date: 2025-07-13`).

All definitions, lemmas, propositions, theorems, and witnesses are proved inside `namespace Papers.arxiv_2507_09605` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or `sorry`s.

## Formalization Notes

Notes on source statements in Izabella Łaba, Mukul Rai Choudhuri, and Joshua Zahl, *"A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method"* (`arXiv:2507.09605`, staged source file `2025-07-12-planebrush.tex`, `Publication Date: 2025-07-13` per `SOURCE_LICENSE.txt`, which omits an explicit `vN` version suffix).

### 1. Ambient Dimension in the Distinct-Directions Remark of Theorem `\ref{thm-pb4}`

- **Compiled location**: Section 2, Theorem `\ref{thm-pb4}` (`2025-07-12-planebrush.tex`, line 174).
- **Source phrasing**: Theorem `\ref{thm-pb4}` assumes a plany set $\mathcal{L}$ of distinct lines in $\mathbb{F}_q^n$ with at most $2q$ lines in any common $2$-plane, at most $3q^2$ lines in any common $3$-plane, and $|\mathcal{L}| \le 4q^3$, and remarks: *"In particular, this holds if all lines point in different directions."* (Earlier, Section 2 sets the standing assumption $n \ge 2$ and $q > 600$ prime at line 134, while Section 5 specializes the $3$-space foliation display to $\mathbb{F}_q^4$ at line 476.)
- **Note**: When all lines in $\mathcal{L}$ have pairwise distinct directions, the $2$-plane bound ($\le q + 1 \le 2q$) and $3$-plane bound ($\le q^2 + q + 1 \le 3q^2$) hold in every dimension $n$, whereas $|\mathcal{L}| \le 4q^3$ is guaranteed by distinct directions only when $n \le 4$ (since $|\mathbb{P}\mathbb{F}_q^n| = \sum_{i=0}^{n-1} q^i > 4q^3$ for $n \ge 5$).
- **Counterexample in Lean**: `Papers.arxiv_2507_09605.exists_plany_five_dim_distinct_directions_gt` (and its $\mathbb{F}_{601}$ specialization `prime601_plany_five_dim_distinct_directions_gt`) in [Witnesses.lean](Papers/arxiv_2507_09605/Witnesses.lean) constructs, for any finite field $\mathbb{F}_q$ with $q > 4$ (in particular $q > 600$), the family
  $$\mathcal{L} = \{ \{(t, t a, a + t b, b + t c, c + t d) : t \in \mathbb{F}_q\} : a,b,c,d \in \mathbb{F}_q \} \subset \mathbb{F}_q^5,$$
  and proves that $\mathcal{L}$ is plany (`IsPlanyLines`), has pairwise distinct directions, satisfies both the $2$-plane ($\le 2q$) and $3$-plane ($\le 3q^2$) bounds, and has cardinality $|\mathcal{L}| = q^4 > 4q^3$.
- **Formalization treatment**:
  - `planebrush_lines_bound` retains unrestricted ambient dimension `n : ℕ` under the explicit hypothesis `L.card ≤ 4 * Fintype.card F ^ 3`.
  - `planebrush_lines_bound_of_distinct_directions` adds the explicit hypothesis `hn : n ≤ 4` so that distinct directions imply `L.card ≤ 4 * Fintype.card F ^ 3`.
  - `planebrush_plany_kakeya_four_bound` treats plany Kakeya sets in $\mathbb{F}_q^4$ (`Fin 4 → F`) without any additional hypothesis.

## Source & Attribution

- **Title**: *A bound for plany Kakeya sets in $\mathbb{F}_q^4$ using the planebrush method*
- **Author(s)**: Izabella Łaba, Mukul Rai Choudhuri, Joshua Zahl
- **Copyright**: Copyright © 2025 Izabella Łaba, Mukul Rai Choudhuri, Joshua Zahl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09605 (`arXiv:2507.09605v1`); DOI: https://doi.org/10.1007/s40687-025-00594-8; Res Math Sci 13, 13 (2026); staged TeX source `2025-07-12-planebrush.tex` (`Publication Date: 2025-07-13` per `SOURCE_LICENSE.txt`, which leaves `arXiv ID:` blank and omits an explicit `vN` version suffix; no separate arXiv metadata JSON file is included in the staged offline source bundle).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Natural generalizations**:
  - The standing prime assumption $q > 600$ is generalized throughout (`cordprop`, `cordprop'`, `hbprop0`, `hbprop0'`, `thm-pb4`) to any finite field `[Field F] [Fintype F]` with `600 < Fintype.card F` (all prime powers $q > 600$, as well as all primes $q > 600$).
  - `dvir_finiteField_kakeya` and `cordoba_union_card_ge` hold for all finite fields without a $q > 600$ threshold.
  - Line-union bounds (`cordoba_lines_bound`, `hairbrush_lines_bound`, `planebrush_lines_bound`) hold for every `n : ℕ` (including `n = 0, 1` as well as `n ≥ 2`).
  - `hairbrush_dense_lines_bound` omits the redundant hypothesis $X \subseteq \bigcup_{l \in \mathcal{L}} l$ from Proposition `\ref{hbprop0}'`.
- **Minor proof-text adjustments**:
  - In Proposition `\ref{hbprop0}'` (`2025-07-12-planebrush.tex` line 243), the unbound notation $|l \cap X'|$ is read as $|l \cap X|$ matching lines 266 and 490.
  - In Section 5 (line 404), the threshold constant is read as $\frac{1}{2} \cdot 10^{-5}$ so `|\mathcal{L}_1| \ge \frac{1}{2} \cdot 10^{-5} q^3 |\mathcal{L}|^2 / |X|^2` follows from `|\mathcal{L}_1| \ge 10^{-5} q^3 |\mathcal{L}|^2 / |X|^2 - 2q^2`.
  - In Section 5 (line 452), `\mathcal{L}_1'` uses threshold $|P_1' \cap l| > q / 100$ matching the complement estimate in line 466 (`q/100`) and the restriction loss in line 488.
- **Statement note (`## Formalization Notes`)**: As detailed in `## Formalization Notes`, the parenthetical distinct-directions remark in Theorem `\ref{thm-pb4}` (line 174) requires ambient dimension $n \le 4$ to imply $|\mathcal{L}| \le 4q^3$; see `planebrush_lines_bound_of_distinct_directions` and the 5-dimensional counterexample `exists_plany_five_dim_distinct_directions_gt`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2507_09605.lean](Papers/arxiv_2507_09605/) | Public umbrella exporting all six submodules |
| [Defs.lean](Papers/arxiv_2507_09605/Defs.lean) | Affine flats, projective directions `lineDir`, `IsKakeyaSet`, `IsPlanyLines`, `IsPlanyKakeya`, foliation lemmas |
| [DvirKakeya.lean](Papers/arxiv_2507_09605/DvirKakeya.lean) | Polynomial-method proof of Dvir's theorem (`ffk`) |
| [CordobaHairbrush.lean](Papers/arxiv_2507_09605/CordobaHairbrush.lean) | Córdoba's lemma (`cordlemma`), `cordprop'`, `cordprop`, and Wolff's hairbrush (`hbprop0'`, `hbprop0`) |
| [PlanebrushClaims.lean](Papers/arxiv_2507_09605/PlanebrushClaims.lean) | Section 5 multiplicity retention (Claim 1), base point (Claim 2), `\eqref{pbcount}`, separation (Claim 3), 3-space foliation |
| [Planebrush.lean](Papers/arxiv_2507_09605/Planebrush.lean) | Threshold branch, Case 1, Case 2, strong induction, and Theorem `\ref{thm-pb4}` in $\mathbb{F}_q^4$ |
| [Witnesses.lean](Papers/arxiv_2507_09605/Witnesses.lean) | Proper plany Kakeya construction in $\mathbb{F}_q^4$, $\mathbb{F}_{601}$ joint witnesses, Córdoba sharpness, non-plany negative witness, and 5D distinct-directions counterexample |

## Source-to-Lean Correspondence

| Source item (`2025-07-12-planebrush.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Sec. 2, Def. Kakeya set (L111–113) | `IsKakeyaSet` | `mk'` and parametric characterizations |
| Sec. 2, Theorem `\ref{ffk}` (L124–127) | `dvir_finiteField_kakeya`, `dvir_finiteField_kakeya_explicit` | Unconditional polynomial-method proof (`|K| ≥ q^n / n^n`) |
| Sec. 2, Prop. `\ref{cordprop}` (L138–145) | `cordoba_lines_bound`, `cordoba_kakeya_bound` | Explicit constant `1 / 540000` |
| Sec. 2, Prop. `\ref{hbprop0}` (L153–159) | `hairbrush_lines_bound`, `hairbrush_kakeya_three_bound` | Explicit constant `1 / 360000` |
| Sec. 2, Def. plany set / Kakeya (L166–168) | `IsPlanyLines`, `IsPlanyKakeya` | Hereditary under line subsets |
| Sec. 2, Theorem `\ref{thm-pb4}` (L173–179) | `planebrush_lines_bound`, `planebrush_lines_bound_of_distinct_directions`, `planebrush_plany_kakeya_four_bound` | Explicit constant `1 / 2000000`; `n ≤ 4` for distinct-directions remark |
| Sec. 3, Lemma `\ref{cordlemma}` (L194–221) | `cordoba_union_card_ge`, `cordoba_union_card_ge_of_min_card` | Sharp for two intersecting lines |
| Sec. 3, Prop. `\ref{cordprop}'` (L224–229) | `cordoba_dense_lines_bound`, `cordoba_dense_lines_bound_explicit` | Used inside hairbrush and 2-plane step |
| Sec. 4, Prop. `\ref{hbprop0}'` (L242–299) | `hairbrush_dense_lines_bound`, `hairbrush_dense_lines_bound_explicit` | Applied inside each 3-space of foliation |
| Sec. 5, Claim 1 (L316–341) | `claim_multiplicity` | At least 99% of incidences on `richPoints L` |
| Sec. 5, Claim 2 (L350–370) | `claim_planebrush_base` | Base point `x₁` via Cauchy–Schwarz |
| Sec. 5, `\eqref{pbcount}` (L384–402) | `card_planebrushLines_ge` | Double-counting correction `- 2q^2` |
| Sec. 5, Claim 3 (L427–447) | `mem_planebrushLines_of_mem_planebrushMultiPoints`, `disjoint_planebrushMultiPoints_compl`, `card_planebrushMultiPoints_add_compl_le` | Separation of `planebrushMultiPoints` and `planebrushComplLines` |
| Sec. 5, 3-space foliation (L474–487) | `exists_unique_three_flat_of_mem_planebrushLines_not_le`, `pairwiseDisjoint_flatPoints_sdiff_of_isFlatOfDim_three` | Unique 3-flat containing `P` and `l` |
| Sec. 5, Induction (L404–511) | `planebrush_lines_bound_explicit` | Strong induction on `L.card` |
