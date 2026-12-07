# Borel 1 Type Mappings and the Respective Equi-Families (`arXiv:2512.15912v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marek Balcerzak, Ľubica Holá, Olena Karlova, and Piotr Szuca, *"Borel 1 type mappings and the respective equi-families"* (`arXiv:2512.15912v3`).

## Source & Attribution

- **Title**: *Borel 1 type mappings and the respective equi-families*
- **Author(s)**: Marek Balcerzak, Ľubica Holá, Olena Karlova, Piotr Szuca
- **Copyright**: Copyright © 2026 Marek Balcerzak, Ľubica Holá, Olena Karlova, Piotr Szuca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15912 (`arXiv:2512.15912v3`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, example, lemma, proposition, theorem, and corollary in `Equi_properties.tex` (`arXiv:2512.15912v3`) is formalized in Lean 4 inside `namespace Papers.arxiv_2512_15912` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Single-map properties and implication hierarchies (Section 2.1)**: Weakly separated `(WS)`, fragmentable `(Frag)`, cliquish `(Cliq)`, Lebesgue property `(LP)`, generalized Lebesgue property `(GLP)`, point of continuity property `(PCP)`, pointwise discontinuous `(PWD)`, Borel class 1 `(Borel 1)`, and Lee–Tang–Zhao `(LTZ)`, together with the full topological and metric implication diagrams (Theorems 2.2 and 2.4) and the six-/seven-way equivalences on hereditarily Baire metric spaces (Corollary 2.6).
- **Counterexamples and Baire characterizations (Sections 2.2–2.3)**: Separations on `ℚ`, `cantorSet ⊆ ℝ`, `TopologicalSpace.SorgenfreyLine`, nonseparable metric spaces, and (under explicit hypotheses `Cardinal.MartinsAxiomFull.{0}` and `¬ Cardinal.ContinuumHypothesis`, matching Example 2.10) an uncountable Q-set `X ⊆ ℝ` into `Metric.DiscreteZeroOne X`, followed by the characterizations of Baire spaces and hereditarily Baire spaces (Lemma 2.11, Propositions 2.12–2.13, Corollary 2.14, Remark 2.15).
- **Equi-families, orbit reduction, pointwise closures, and functions of two variables (Sections 3.1–3.3)**: Reduction of equi-properties of `ℱ ⊆ Y ^ X` to single-map properties of the orbit map `orbitFun ℱ : X → (ℱ →ᵤ Y)` via the bounded metric `Metric.TruncatedMetric Y` (`d^*(x, y) = min(d(x, y), 1)`), dense $G_\delta$ equicontinuity loci (Propositions 3.3–3.7), preservation under closure in the topology of pointwise convergence (Propositions 3.8–3.12), positive resolution of Problem 3.13 (Problem 3.7 of Balcerzak–Kania–Szuca) for separately equicontinuous families (Corollary 3.14), negative resolution of Problem 3.15 (Problem 3.11 of Balcerzak–Kania–Szuca) via a Bernstein diagonal indicator, joint Borel class $\alpha$ measurability under equi-$\alpha$-GLP $x$-sections (`1 ≤ α < ω₁`) (Theorem 3.20), and the generalization of Grande's theorem (Corollary 3.21).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Cardinal.MartinsAxiomFull.{0}` and `¬ Cardinal.ContinuumHypothesis` (`PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom`) passed as explicit theorem parameters to `Papers.arxiv_2512_15912.example_2_8` (and `Descriptive.exists_uncountable_qSet_real_of_martinsAxiomFull_not_ch`).

## Formalization Notes

Several Lean declaration names retain numbering from `arXiv:2512.15912v1` prior to the insertion of the LTZ definition as Definition 2.3 and additional remarks/definitions in `arXiv:2512.15912v3` (for example, `theorem_2_3` corresponds to Theorem 2.4, `corollary_2_4_*` to Corollary 2.6, `example_2_5`–`example_2_8` to Examples 2.7–2.10, `lemma_2_9`–`corollary_2_12` to Lemma 2.11–Corollary 2.14, `corollary_3_13*` to Corollary 3.14, `problem_3_11_counterexample*` to Problem 3.15, `theorem_3_16` to Theorem 3.20, and `corollary_3_17` to Corollary 3.21).

## Module Map

| Source Section (`Equi_properties.tex`, v3) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §2.1 Definitions (Definition 2.1, Definition 2.3) | [`Papers/arxiv_2512_15912/SingleMapDefs.lean`](Papers/arxiv_2512_15912/SingleMapDefs.lean) | `TopologicalSpace.IsHereditarilyBaireSpace`, `IsWeaklySeparated`, `IsFragmentable`, `IsCliquish`, `HasLP`, `HasGLP`, `HasPCP`, `HasPWD`, `HasLTZ` |
| §2.1 Theorems (Theorem 2.2, Theorem 2.4, Corollary 2.6) | [`Papers/arxiv_2512_15912/SingleMap.lean`](Papers/arxiv_2512_15912/SingleMap.lean) | `theorem_2_2`, `theorem_2_3`, `corollary_2_4_tfae`, `corollary_2_4_separable_tfae`, `singleMap_hierarchy_witness` |
| §2.2 Examples (Examples 2.7–2.10) & §2.3 Characterizations (Lemma 2.11, Propositions 2.12–2.13, Corollary 2.14, Remark 2.15) | [`Papers/arxiv_2512_15912/Counterexamples.lean`](Papers/arxiv_2512_15912/Counterexamples.lean) | `example_2_5`, `example_2_6`, `TopologicalSpace.SorgenfreyLine.instIsHereditarilyBaireSpace`, `example_2_7`, `Descriptive.exists_uncountable_qSet_real_of_martinsAxiomFull_not_ch`, `example_2_8`, `remark_2_9_nonseparable_id`, `lemma_2_9`, `proposition_2_10`, `proposition_2_11`, `corollary_2_12`, `remark_2_13`, `counterexamples_nondegenerate_witness` |
| §3.1 Equi-families (Definition 3.1, Proposition 3.3, Remark 3.4, Propositions 3.5–3.7) & §3.2 Pointwise closures (Propositions 3.8–3.12) | [`Papers/arxiv_2512_15912/EquiFamilies.lean`](Papers/arxiv_2512_15912/EquiFamilies.lean) | `IsEquiWeaklySeparated`, `IsEquiBaireOne`, `IsEquiFragmentable`, `IsEquiCliquish`, `IsEquiLP`, `IsEquiGLP`, `HasPECP`, `orbitFun`, `proposition_3_3`, `truncateFamily`, `remark_3_4`, `remark_3_4_metric`, `HasPECP.isEquiBaireOne`, `isEquiBaireOne_iff_hasPECP`, `IsEquiGLP.isEquiCliquish`, `IsEquiBaireOne.isEquiCliquish`, `equicontinuityPoints`, `proposition_3_7`, `EquicontinuousAt.closure_pi`, `IsEquiBaireOne.closure_pi`, `IsEquiLP.closure_pi`, `IsEquiWeaklySeparated.closure_pi`, `proposition_3_12`, `equiFamilies_nondegenerate_witness` |
| §3.3 Functions on $X \times Y$ (Corollary 3.14, Problem 3.15, Remark 3.16, Definition 3.17, Theorem 3.20, Corollary 3.21) | [`Papers/arxiv_2512_15912/TwoVariables.lean`](Papers/arxiv_2512_15912/TwoVariables.lean) | `IsSeparatelyEquicontinuous`, `isWeaklySeparated_of_separately_continuous`, `corollary_3_13`, `corollary_3_13_metric`, `corollary_3_13_polish`, `separateEquicontinuity_nondegenerate_witness`, `bernsteinDiagIndicator`, `not_isBaireOne_domRestrict_bernsteinDiagIndicator`, `not_isEquiBaireOne_domRestrict_bernsteinDiagSeq`, `problem_3_11_counterexample`, `problem_3_11_counterexample_comeager`, `remark_3_12_orbit`, `IsBorelClass`, `HasAlphaGLP`, `IsEquiAlphaGLP`, `hasAlphaGLP_iff_isSelivanovDelta0`, `hasAlphaGLP_succ_iff`, `theorem_3_16`, `corollary_3_17`, `twoVariables_nondegenerate_witness` |
| Top-level umbrella | [`Papers/arxiv_2512_15912.lean`](Papers/arxiv_2512_15912/) | Re-exports all modules of `Papers.arxiv_2512_15912` |
