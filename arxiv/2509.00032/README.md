# Formalization of `arXiv:2509.00032v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **${\Omega \choose T}\neq {\Omega \choose \Gamma}$** by Dominic van der Zypen.

## Formalization Notes

All definitions, propositions, and theorem statements in `omega_t_vs_omega_gamma.tex` (`arXiv:2509.00032v1`) — in particular Proposition 2.1(1)–(4) and the main separation $\binom{\Omega}{\mathrm{T}} \neq \binom{\Omega}{\Gamma}$ — hold verbatim without any hypothesis or conclusion modification.

During formalization, we noted two minor typographical slips in intermediate proof steps of Proposition 2.1. Neither affects the validity of Proposition 2.1; both are documented below together with formal witnesses and the intended intermediate statements on `Papers.arxiv_2509_00032.AlephOneDownSet` in `Papers/arxiv_2509_00032/SelectionSeparation.lean`.

---

### 1. Finite-Subfamily Union in the Proof of Proposition 2.1(1) (`\label{main}`, line 96)

- **Source location**: `omega_t_vs_omega_gamma.tex` (`arXiv:2509.00032v1`), Section 2, Proof of Proposition 2.1(1), lines 94–97:
  > *"Suppose $\alpha$ is only covered by finitely many members $U_1,\ldots, U_n\in {\mathcal U}$. But then, $\beta:=\bigcup{\mathcal U}\in \aleph_1$ is not covered by any member of $\{U_1,\ldots, U_n\}$."*
- **Formalization note**: By Definition 1.1(2) (`\label{cov}`, line 42), any cover $\mathcal{U}$ of $\aleph_1$ satisfies $\bigcup \mathcal{U} = \aleph_1$, which is the whole space rather than an element (proper initial segment) of $\aleph_1$. The intended ordinal is the union $\beta := \bigcup \{U_1, \ldots, U_n\} \in \aleph_1$ of the finitely many proper initial segments $U_1, \ldots, U_n \in \mathcal{U}$ assumed to cover $\alpha$.
- **Formal counterexample to the literal intermediate expression**: `Papers.arxiv_2509_00032.not_exists_sUnion_eq_Iio_of_isProperCover_alephOneDownSet` (`Papers/arxiv_2509_00032/SelectionSeparation.lean`) proves that for every proper cover `𝒰` of `AlephOneDownSet` (for instance `Papers.arxiv_2509_00032.initialSegmentCover_alephOneDownSet`), `⋃₀ 𝒰` equals `Set.univ` and is never equal to `Set.Iio β` for any `β : AlephOneDownSet`.
- **Amended intermediate lemma and Proposition 2.1(1)**: `Papers.arxiv_2509_00032.existsUnique_sUnion_eq_Iio_of_finite_alephOneDownSet` and `Papers.arxiv_2509_00032.exists_sUnion_subset_Iio_of_finite_alephOneDownSet` prove that for every finite family `ℱ` of proper open subsets of `AlephOneDownSet`, `⋃₀ ℱ = Set.Iio β` for a unique `β : AlephOneDownSet`; Proposition 2.1(1) itself holds verbatim as `Papers.arxiv_2509_00032.isLargeCover_of_properCover_alephOneDownSet`.

---

### 2. Direction of the Empty Star Difference in the Proof of Proposition 2.1(3) (`\label{main}`, lines 107–109)

- **Source location**: `omega_t_vs_omega_gamma.tex` (`arXiv:2509.00032v1`), Section 2, Proof of Proposition 2.1(3), lines 107–110:
  > *"Let $\alpha,\beta\in \aleph_1$. We may assume that $\alpha<\beta$. Then ${\mathcal U}_\alpha\setminus {\mathcal U}_\beta = \emptyset$, which is finite, so ${\mathcal U}$ is a $t$-cover."*
- **Formalization note**: Because every $U \in \mathcal{U}$ is a downward-closed subset (initial segment) of $\aleph_1$, $\alpha < \beta$ and $\beta \in U$ imply $\alpha \in U$. Thus $\mathcal{U}_\beta \subseteq \mathcal{U}_\alpha$, so it is $\mathcal{U}_\beta \setminus \mathcal{U}_\alpha$ that equals $\emptyset$, whereas $\mathcal{U}_\alpha \setminus \mathcal{U}_\beta = \{U \in \mathcal{U} : \alpha \in U \text{ and } \beta \notin U\}$ can be infinite (for example, when $\mathcal{U} = \{[0, \gamma) : \gamma < \omega_1\}$, $\alpha = 0$, and $\beta = \omega$, every $[0, n + 1)$ for $n \in \mathbb{N}$ belongs to $\mathcal{U}_0 \setminus \mathcal{U}_\omega$). Because the definition of a $t$-cover (Subsection 1.1(3), lines 54–57) is symmetric and requires only that *at least one* of $\mathcal{U}_\alpha \setminus \mathcal{U}_\beta$ and $\mathcal{U}_\beta \setminus \mathcal{U}_\alpha$ be finite, Proposition 2.1(3) holds verbatim.
- **Formal counterexample to the literal intermediate equality**: `Papers.arxiv_2509_00032.exists_lt_pointStar_sdiff_infinite_alephOneDownSet` (`Papers/arxiv_2509_00032/SelectionSeparation.lean`) exhibits the proper open cover `𝒰 = Set.range Set.Iio` of `AlephOneDownSet` and points `α = 0 < ω = β` for which `pointStar 𝒰 α \ pointStar 𝒰 β` is infinite (hence nonempty), while `pointStar 𝒰 β \ pointStar 𝒰 α = ∅`.
- **Amended intermediate lemma and Proposition 2.1(3)**: `Papers.arxiv_2509_00032.pointStar_sdiff_pointStar_eq_empty_of_le_alephOneDownSet` proves `pointStar 𝒰 β \ pointStar 𝒰 α = ∅` whenever `α ≤ β`, establishing Proposition 2.1(3) verbatim in `Papers.arxiv_2509_00032.isTCover_of_properCover_alephOneDownSet`.

## Source & Attribution

- **Title**: *${\Omega \choose T}\neq {\Omega \choose \Gamma}$*
- **Author(s)**: Dominic van der Zypen
- **Copyright**: Copyright © 2025 Dominic van der Zypen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00032 (`arXiv:2509.00032v1`, `omega_t_vs_omega_gamma.tex`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2509_00032.lean`, `Papers/arxiv_2509_00032/AlephOneDownSet.lean`, and `Papers/arxiv_2509_00032/SelectionSeparation.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every mathematical definition, proposition, corollary, and remark in the compiled source `omega_t_vs_omega_gamma.tex` (`arXiv:2509.00032v1`):

1. **Thick covers and subcover selection principles** (Section 1, Definition 1.1, Subsections 1.1–1.2, and footnote 1): proper covers (`Topology.IsProperCover`), point stars (`Topology.pointStar`), large covers (`Topology.IsLargeCover`), $\omega$-covers (`Topology.IsOmegaCover`), $t$-covers / $\tau$-covers (`Topology.IsTCover`), $\gamma$-covers (`Topology.IsGammaCover`), both in general hypergraph/set-family generality (`*CoversIn`) and for open covers of topological spaces (`*OpenCovers`), the inclusion $\Gamma \subseteq \mathrm{T}$ (`Topology.IsGammaCover.isTCover`, `Topology.gammaOpenCovers_subset_tOpenCovers`), Tsaban's inclusion $\mathrm{T} \subseteq \Omega$ on nonempty spaces (`Topology.IsTCover.isOmegaCover`), and the subcover selection principle $\binom{\mathfrak{U}}{\mathfrak{V}}$ (`Topology.HasSubcoverSelection`).
2. **The down-set topology on $\aleph_1$ and Proposition 2.1** (Section 2, inside `namespace Papers.arxiv_2509_00032`): the canonical space `Papers.arxiv_2509_00032.AlephOneDownSet` equipping `(Ordinal.omega 1).ToType` with its lower-set topology `Topology.WithLowerSet` (together with an explicit order-preserving homeomorphism `Papers.arxiv_2509_00032.alephOneDownSetHomeomorphIio` to `Topology.WithLowerSet (Set.Iio (Ordinal.omega 1))`), the characterization of open sets as $\aleph_1$ or principal initial segments $[0, \beta)$ ($\tau = \aleph_1 \cup \{\aleph_1\}$), and all four parts of Proposition 2.1 showing that every proper open cover of $(\aleph_1, \tau)$ is a large cover, an $\omega$-cover, and a $t$-cover, and is never a $\gamma$-cover (supported by the general cofinality dichotomy `(gammaOpenCovers α).Nonempty ↔ (Ordinal.type (· < ·)).cof = ℵ₀` on well-ordered lower-set spaces).
3. **Separation of $\binom{\Omega}{\mathrm{T}}$ and $\binom{\Omega}{\Gamma}$** (Title, Abstract, and Section 2 concluding remarks): equivalence of $\binom{\Omega}{\Gamma}$ with the Gerlits–Nagy $\gamma$-property (`Topology.hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff`), the universal implication $\binom{\Omega}{\Gamma} \Rightarrow \binom{\Omega}{\mathrm{T}}$ (`Topology.HasSubcoverSelection.omega_t_of_omega_gamma`), and the separation $\binom{\Omega}{\mathrm{T}} \neq \binom{\Omega}{\Gamma}$ witnessed on `Papers.arxiv_2509_00032.AlephOneDownSet` (`Papers.arxiv_2509_00032.omega_t_ne_omega_gamma_alephOneDownSet`, `Papers.arxiv_2509_00032.exists_topologicalSpace_omega_t_not_omega_gamma`, `Papers.arxiv_2509_00032.omega_choose_t_ne_omega_choose_gamma`).

Every declaration in `Papers.arxiv_2509_00032` and its supporting modules `PaperLib.Topology.SelectionPrinciples.ThickCovers` and `PaperLib.Topology.Order.LowerSetOrdinal` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero additional axioms, and zero conditional hypotheses. Two minor typographical slips in intermediate lines of the paper's proof of Proposition 2.1 (which do not affect Proposition 2.1 or any theorem statement) are recorded in `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1.1, footnote 1, & Subsection 1.1 (lines 35–65) | `PaperLib/Topology/SelectionPrinciples/Covers.lean`, `PaperLib/Topology/SelectionPrinciples/ThickCovers.lean` | `Topology.IsProperCover`, `Topology.pointStar`, `Topology.IsLargeCover`, `Topology.IsOmegaCover`, `Topology.IsTCover`, `Topology.IsGammaCover`, `Topology.properCoversIn`, `Topology.largeCoversIn`, `Topology.omegaCoversIn`, `Topology.tCoversIn`, `Topology.gammaCoversIn`, `Topology.properOpenCovers`, `Topology.largeOpenCovers`, `Topology.omegaOpenCovers`, `Topology.tOpenCovers`, `Topology.gammaOpenCovers`, `Topology.IsGammaCover.isLargeCover`, `Topology.IsGammaCover.isTCover`, `Topology.IsTCover.isOmegaCover`, `Topology.gammaOpenCovers_subset_tOpenCovers` |
| Section 1, Subsection 1.2 & Section 2 Gerlits–Nagy remark (lines 68–75, 132–135) | `PaperLib/Topology/SelectionPrinciples/ThickCovers.lean` | `Topology.HasSubcoverSelection`, `Topology.hasSubcoverSelection_iff`, `Topology.HasSubcoverSelection.refl`, `Topology.HasSubcoverSelection.mono`, `Topology.not_hasSubcoverSelection_of_nonempty_of_eq_empty`, `Topology.hasSubcoverSelection_omegaOpenCovers_gammaOpenCovers_iff`, `Topology.HasSubcoverSelection.omega_t_of_omega_gamma` |
| Well-ordered lower-set topologies & cofinality theory (supporting Section 2) | `PaperLib/Topology/Order/LowerSetOrdinal.lean` | `Topology.IsLowerSet.isOpen_iff_eq_univ_or_exists_eq_Iio`, `Topology.IsLowerSet.existsUnique_eq_Iio_of_isOpen_ne_univ`, `Order.countable_of_wellFoundedLT_finite_Iio`, `Topology.IsLowerSet.omegaOpenCovers_eq_properOpenCovers`, `Topology.IsLowerSet.largeOpenCovers_eq_properOpenCovers`, `Topology.IsLowerSet.countable_of_mem_gammaOpenCovers`, `Topology.IsLowerSet.gammaOpenCovers_eq_empty_of_aleph0_lt_cof`, `Topology.IsLowerSet.nonempty_gammaOpenCovers_iff_cof_eq_aleph0` |
| Section 2, space $(\aleph_1, \tau)$ (lines 78–80) | `Papers/arxiv_2509_00032/AlephOneDownSet.lean` | `Papers.arxiv_2509_00032.AlephOneDownSet`, `Papers.arxiv_2509_00032.typeLT_alephOneDownSet`, `Papers.arxiv_2509_00032.card_alephOneDownSet`, `Papers.arxiv_2509_00032.cof_typeLT_alephOneDownSet`, `Papers.arxiv_2509_00032.isOpen_alephOneDownSet_iff_eq_univ_or_exists_eq_Iio`, `Papers.arxiv_2509_00032.alephOneDownSetHomeomorphIio` |
| Section 2, Proposition 2.1 (`\label{main}`, lines 82–121) | `Papers/arxiv_2509_00032/SelectionSeparation.lean` | `Papers.arxiv_2509_00032.isLargeCover_of_properCover_alephOneDownSet`, `Papers.arxiv_2509_00032.isOmegaCover_of_properCover_alephOneDownSet`, `Papers.arxiv_2509_00032.isTCover_of_properCover_alephOneDownSet`, `Papers.arxiv_2509_00032.not_isGammaCover_of_subset_isOpen_alephOneDownSet`, `Papers.arxiv_2509_00032.alephOneDownSet_cover_properties`, `Papers.arxiv_2509_00032.initialSegmentCover_alephOneDownSet` |
| Abstract & Section 2 separation of $\binom{\Omega}{\mathrm{T}}$ and $\binom{\Omega}{\Gamma}$ (lines 24–28, 123–138) | `Papers/arxiv_2509_00032/SelectionSeparation.lean` | `Papers.arxiv_2509_00032.hasSubcoverSelection_omega_t_alephOneDownSet`, `Papers.arxiv_2509_00032.not_hasSubcoverSelection_omega_gamma_alephOneDownSet`, `Papers.arxiv_2509_00032.not_hasGammaProperty_alephOneDownSet`, `Papers.arxiv_2509_00032.omega_t_ne_omega_gamma_alephOneDownSet`, `Papers.arxiv_2509_00032.exists_topologicalSpace_omega_t_not_omega_gamma`, `Papers.arxiv_2509_00032.omega_choose_t_ne_omega_choose_gamma` |

## Verification

- Build: `lake build --no-ansi -q PaperLib.Topology.SelectionPrinciples.ThickCovers PaperLib.Topology.Order.LowerSetOrdinal 'Papers.arxiv_2509_00032'`
- Lint: `lake exe runLinter --no-build PaperLib.Topology.SelectionPrinciples.ThickCovers PaperLib.Topology.Order.LowerSetOrdinal 'Papers.arxiv_2509_00032'`
- Module system: `lake exe module-system PaperLib.Topology.SelectionPrinciples.ThickCovers PaperLib.Topology.Order.LowerSetOrdinal 'Papers.arxiv_2509_00032'`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2509_00032'`
