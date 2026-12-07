# Formalization of `arXiv:2507.11556v1`: *A Perturbative Multiplicity Theorem for the Borsuk–Ulam Setting*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

> **Notice on Refuted Claims:** Every quantitative and generic multiplicity claim of
> `arXiv:2507.11556v1` — `Theorem [Perturbed Borsuk--Ulam Multiplicity]`
> (`document.tex:37-43`), `Step 2` (`document.tex:61`), `Step 3` (`document.tex:65-67`), and
> `Step 4` (`document.tex:71`) — does not hold as stated under the paper's own standing assumptions.
> Accordingly, this formalization proves all sound definitions, symmetry properties, classical
> Borsuk–Ulam consequences, unbounded **even**-multiplicity witnesses, and genuinely
> $\epsilon$-varying smooth transverse families under standard Lean axioms, and proves formal
> **standard-Lean-axioms** refutations of every false claim in
> `Papers/arxiv_2507_11556/PerturbedMultiplicityDisproof.lean` (omitting only dependent false
> claims; no sound claims are omitted). See `## Formalization Notes`.

## Formalization Notes

Compiled source examined: `document.tex` (`arXiv:2507.11556v1`,
*A Perturbative Multiplicity Theorem for the Borsuk--Ulam Setting*).

### 1. Antipodal Fixed Points at the Poles (`Step 3`, `document.tex:65-67`)

- **Compiled claim**: `Step 3` asserts that antipodal solutions of $F_\epsilon(x) = 0$ occur in
  pairs *"unless $x = -x$, which only happens at two points: the north and south poles. However,
  those are counted only once"*, and concludes that the finite count $N_\epsilon$ is therefore odd.
- **Note**: On the unit Euclidean sphere $S^2 \subset \mathbb{R}^3$, every point satisfies
  $\|x\| = 1$, so $x = -x$ implies $2x = 0$, contradiction. In particular, the north pole $(0,0,1)$
  and south pole $(0,0,-1)$ are antipodal images of each other rather than fixed points of
  $x \mapsto -x$. Every finite antipodal-invariant subset $\mathrm{Fix}(f) \subseteq S^2$ decomposes
  into disjoint 2-element antipodal pairs $\{x, -x\}$ and therefore has **even** cardinality
  (never odd).
- **Formalization & Refutation**:
  - `Papers.arxiv_2507_11556.antipodal_ne_self_sphere`
  - `Papers.arxiv_2507_11556.even_ncard_coincidenceSet`
  - `Papers.arxiv_2507_11556.not_exists_pole_eq_neg`
  - `Papers.arxiv_2507_11556.not_coincidence_card_odd`

### 2. Perturbed Odd Multiplicity (`Theorem [Perturbed Borsuk--Ulam Multiplicity]`, `document.tex:37-43`)

- **Compiled claim**: For a smooth family $f_\epsilon : S^2 \to \mathbb{R}^2$ such that $f_0$
  satisfies Borsuk–Ulam and $f_\epsilon$ is generic in $C(S^2, \mathbb{R}^2)$ for $\epsilon > 0$,
  for sufficiently small $\epsilon > 0$ the coincidence set $\mathrm{Fix}_\epsilon$ is claimed to
  consist of a *"finite and odd number of solutions"*, specifically *"1 (at $\epsilon = 0$) to
  3, 5, 7, or more"* (`document.tex:42`, also echoed in the abstract at `document.tex:22`).
- **Note**: Because `Papers.arxiv_2507_11556.even_ncard_coincidenceSet` forces every
  finite $\mathrm{Fix}(f_\epsilon)$ to have even cardinality (and at least `2` for continuous maps by
  `Papers.arxiv_2507_11556.two_le_ncard_coincidenceSet_of_finite`), the numbers `1`, `3`, `5`, `7`
  and every odd integer are unattainable for **every** 1-parameter family
  (`Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_odd` and
  `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_odd_nhds`), and no residual subset
  $G \subseteq C(S^2, \mathbb{R}^2)$ can ever yield finite odd coincidence sets
  (`Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_residual_odd`). Moreover, the
  genuinely $\epsilon$-varying smooth ($C^\infty$) family
  `f ε (x₀, x₁, x₂) = (x₀ + ε x₂, x₁)` satisfies every standing hypothesis (distinctness in
  $\epsilon$, ambient smoothness, manifold `ContMDiff`, Borsuk–Ulam at $\epsilon = 0$, and smooth
  transversality of $F_\epsilon$ to $0$ at every zero) and has $|\mathrm{Fix}_\epsilon| = 2$ for
  every $\epsilon \in \mathbb{R}$. What *is* valid in `document.tex:42` is unboundedness of the
  (even) multiplicity over smooth maps
  (`Papers.arxiv_2507_11556.exists_smooth_map_coincidence_card_ge`) and smooth 1-parameter
  families (`Papers.arxiv_2507_11556.exists_smooth_family_coincidence_card_ge`), which achieve
  $2(2k+1)$ antipodal coincidences for every $k \in \mathbb{N}$ and every $\epsilon \neq 0$.
- **Formalization & Refutation**:
  - `Papers.arxiv_2507_11556.exists_smooth_family_finite_even_witness`
  - `Papers.arxiv_2507_11556.exists_smooth_map_coincidence_card_ge`
  - `Papers.arxiv_2507_11556.exists_smooth_family_coincidence_card_ge`
  - `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_odd`
  - `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_odd_nhds`
  - `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_residual_odd`
  - `Papers.arxiv_2507_11556.not_perturbed_borsuk_ulam_multiplicity_smooth_odd`
  - `Papers.arxiv_2507_11556.not_coincidence_card_eq_1_3_5_7`

### 3. $C^0$-Generic Finiteness via Sard's Theorem (`Step 2`, `document.tex:61`)

- **Compiled claim**: `Step 2` claims that for a generic perturbation $f_\epsilon$ in the space
  of **continuous** functions (`document.tex:38`, `L61`), the zero set of $F_\epsilon$ is
  *"transverse to zero. This follows from Sard's theorem and transversality theorems in
  differential topology. Therefore, for small $\epsilon > 0$, the number of zeros of $F_\epsilon$ is
  finite and isolated."*
- **Note**: Sard's theorem and smooth transversality apply to $C^\infty$ (or $C^k$) maps
  under $C^1$/$C^\infty$ topologies, not to merely continuous maps in the Banach space
  $C(S^2, \mathbb{R}^2)$ equipped with the compact-open (supremum-norm) topology. By constructing
  dense open sets `Papers.arxiv_2507_11556.brouwerCoincidenceMultiplicitySet N` of continuous maps
  whose odd difference $F_f$ admits $N$ disjoint Brouwer-stable zeros (certified via
  `TauCeti.brouwerFixedPoint_closedBall`), the Baire category theorem shows that maps with
  **infinite** coincidence set form a residual (comeagre / dense $G_\delta$) set in
  $C(S^2, \mathbb{R}^2)$. (Even if one additionally restricts to $C^\infty$ generic perturbations,
  generic finite coincidence sets still have even cardinality, never odd.)
- **Formalization & Refutation**:
  - `Papers.arxiv_2507_11556.baireSpace_continuousMap_S2_R2`
  - `Papers.arxiv_2507_11556.isOpen_brouwerCoincidenceMultiplicitySet`
  - `Papers.arxiv_2507_11556.dense_brouwerCoincidenceMultiplicitySet`
  - `Papers.arxiv_2507_11556.residual_infinite_coincidenceSet`
  - `Papers.arxiv_2507_11556.not_step2_residual_finite_coincidence`
  - `Papers.arxiv_2507_11556.not_step2_generic_finite_coincidence`

### 4. Odd Bifurcation Splitting (`Step 4`, `document.tex:71`)

- **Compiled claim**: `Step 4` asserts that $F_0$ may have *"a single degenerate solution"* that
  unfolds generically into *"an odd number of solutions nearby"*, such as `3`, `5`, or `7` fixed
  points.
- **Note**: By `Papers.arxiv_2507_11556.two_le_ncard_coincidenceSet_of_finite` and
  `Papers.arxiv_2507_11556.even_ncard_coincidenceSet`, no continuous map $S^2 \to \mathbb{R}^2$
  with finite coincidence set can have `1` solution (it always has at least `2` and an even total),
  and no finite coincidence set for $f_\epsilon$ can have cardinality `1`, `3`, `5`, or `7`.
- **Formalization & Refutation**:
  - `Papers.arxiv_2507_11556.not_odd_bifurcation_splitting_1_3_5_7`

### 5. Minor Metadata Note

- `arxiv_metadata.json` records the author as `Karim Mansour`,
  whereas `document.tex:10` prints `\author{Karem Abdelgalil}`.

Downstream results not formalized (depend on `Theorem [Perturbed Borsuk--Ulam Multiplicity]`): none (`document.tex` Sections 4 and 5 contain only prose remarks and prose conclusions restating the theorem).

## Source & Attribution

- **Title**: *A Perturbative Multiplicity Theorem for the Borsuk-Ulam Setting*
- **Author(s)**: Karim Mansour (listed as `Karim Mansour` in arXiv metadata; listed as `Karem Abdelgalil` in `document.tex:10`)
- **Copyright**: Copyright © 2025 Karim Mansour / Karem Abdelgalil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11556 (`arXiv:2507.11556v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2507_11556` is verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `megatheorem` axioms.
It formalizes the compiled LaTeX source `document.tex`
(`arXiv:2507.11556v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- Domain sphere $S^2$: `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (with its smooth
  2-manifold structure `𝓡 2` and compact/Baire function space $C(S^2, \mathbb{R}^2)$).
- Codomain: `EuclideanSpace ℝ (Fin 2)`.
- Classical Borsuk–Ulam coincidence theorem: imported from
  `PaperLib.Topology.BorsukUlam.OctahedralTucker`.
- Parity via involutive perfect matchings: `TauCeti.Combinatorics.Enumerative.PerfectMatching`.
- Brouwer fixed-point theorem on closed balls: `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint`.

## Module Map

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2507_11556.lean` | Root export module for `Papers.arxiv_2507_11556` |
| `Papers/arxiv_2507_11556/BorsukUlamCoincidence.lean` | `oddDifference`, `coincidenceSet`, antipodal symmetry & even parity, classical Borsuk–Ulam, unbounded even multiplicity `exists_smooth_map_coincidence_card_ge` and `exists_smooth_family_coincidence_card_ge`, and genuinely $\epsilon$-varying transverse smooth witness `exists_smooth_family_finite_even_witness` |
| `Papers/arxiv_2507_11556/PerturbedMultiplicityDisproof.lean` | Formal refutations of `Theorem [Perturbed Borsuk--Ulam Multiplicity]`, `Step 2`, `Step 3`, and `Step 4` under standard Lean axioms |
| `## Formalization Notes` | Mathematical discrepancy notes for all refuted claims in `document.tex` |
