# Formalization of *On the Logical Content of Knowledge Bases* (`arXiv:2503.05355v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the mathematical content of *On the Logical Content of Knowledge Bases* by Alexander V. Gheorghiu (listed as Alexader V. Gheorghiu in arXiv metadata) and Tao Gu (`arXiv:2503.05355v2`) in Lean 4. All definitions, theorems, counterexamples, and repaired statements are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, reusing `Cslib.Logic.PL` for propositional formulae and natural deduction (`IPL`, `CPL`, `ND`, `ND₁`). Two subtleties in the Section 4 hybrid-system summary (`main.tex:446-450`) are documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Logical Content of Knowledge Bases*
- **Author(s)**: Alexander V. Gheorghiu (listed as Alexader V. Gheorghiu in arXiv metadata), Tao Gu
- **Copyright**: Copyright © 2025 Alexander V. Gheorghiu, Tao Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05355 (`arXiv:2503.05355v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2503_05355/AtomicSystem.lean` — higher-level atomic rules, atomic systems, derivations, bases ($\mathfrak{B}_1, \mathfrak{B}_2, \mathfrak{B}_\omega$), conservative simulation $\mathfrak{B}_\omega \to \mathfrak{B}_2$ with fresh atoms, and the Aristotle and parent examples.
- `Papers/arxiv_2503_05355/Semantics.lean` — Figure 1 base-extension semantics (`Supports`, `Consequence`, `Valid`, `ValidConsequence`), rule-to-formula injection $\llbracket - \rrbracket$ and left-inverse $\llparenthesis - \rrparenthesis$, extrinsic unpacking, lottery elimination, persistence, $\lor$ vs. $\oplus$ separation, four negations, atomic closure, and the collapse of $\otimes$ into $\land$.
- `Papers/arxiv_2503_05355/ExtrinsicLogic.lean` — soundness and completeness of the extrinsic fragment $(\multimap, \otimes, \oplus, 0)$ for `CPL` over $\mathfrak{B}_1$ and for `IPL` over $\mathfrak{B}_2$ and $\mathfrak{B}_\omega$.
- `Papers/arxiv_2503_05355/IntrinsicLP.lean` — operational proof-search semantics (`GoalFormula`, `GoalDerives`) for propositional hereditary Harrop logic programming, exact equivalence with intrinsic Figure 1 support, and soundness in `IPL`.
- `Papers/arxiv_2503_05355/InquisitiveLogic.lean` — General Inquisitive Logic (`InqL` = `IPL` + generalized Kreisel–Putnam), rule dualization, admissible-closure distributivity, resolution normal form, and soundness and completeness (both validity and sequent consequence) of the hybrid $(\multimap, \land, \lor, 0)$ semantics over $\mathfrak{B}_\omega$.
- `Papers/arxiv_2503_05355/HybridCounterexamples.lean` — Stafford's Logic over $\mathfrak{B}_1$ (`IPL ⊊ StaffordsLogic ⊊ CPL` and strict incomparability with `InqL`), compiling counterexamples for the two Section 4 hybrid-system notes (`main.tex:446-450`), and concrete non-vacuity witnesses on `Atom := ℕ`.

## Upstream Dependencies

This formalization directly builds on `Cslib` propositional logic without duplicating its syntax or natural deduction calculus:

- `Cslib.Logic.PL.Proposition`, `Cslib.Logic.PL.IPL`, `Cslib.Logic.PL.CPL`
- `Cslib.Logic.PL.NaturalDeduction.Derivation`, `ND`, `ND₁`, `Equiv`, `derivableIn_cut`, `derivableIn_weaken`, `derivableIn_weaken_ax`, `derivableIn_nd₁_iff_derivableIn_nd_empty`, `lem`
- `Cslib.Logic.InferenceSystem.DerivableIn`

## Main Definitions and Results

All declarations live inside `namespace Papers.arxiv_2503_05355`.

| Source reference (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §1 Aristotle example (`main.tex:100-115`) | `aristotleBase`, `aristotle_mortal_socrates` | First-level atomic system deriving `AristotleAtom.mortal socrates` |
| §2 Parent example (`main.tex:160-169`) | `parentBase`, `alice_older_than_bob` | Second-level atomic system with discharge deriving `ParentAtom.isOlder` |
| §2 Definition 1 (`main.tex:177-195`) | `AtomicRule`, `AtomicRule.zeroth`, `AtomicRule.first`, `AtomicRule.HasLevel`, `AtomicRule.hasLevel_zero_iff`, `AtomicRule.hasLevel_one_iff`, `AtomicRule.hasLevel_add_two_iff`, `AtomicRule.hasLevel_mono` | $n$th-level atomic rules and level cumulativity |
| §2 Atomic System & Derivation (`main.tex:197-227`) | `AtomicSystem`, `AtomicDerivation`, `Derives`, `Derives.derives_iff_nonempty_derivation`, `Derives.derives_iff_union`, `Derives.of_admissible`, `Derives.exists_finite` | Atomic systems, derivation trees, deduction/union, admissibility cut, and compactness |
| §2 Basis, Base-extension, $\mathfrak{B}_1, \mathfrak{B}_2, \mathfrak{B}_\omega$ (`main.tex:232-250`) | `Basis`, `BaseExtends`, `basis1`, `basis2`, `basisOmega` | Bases and base-extension relations |
| §2 $\mathfrak{B}_\omega$ simulation in $\mathfrak{B}_2$ (`main.tex:252`) | `reduceToBasis2`, `reduceToBasis2_mem_basis2`, `derives_reduceToBasis2_iff` | Conservative reduction of any $\mathfrak{B}_\omega$-system to $\mathfrak{B}_2$ using fresh activation atoms |
| §3–§4 Figure 1 semantics & $\llbracket - \rrbracket / \llparenthesis - \rrparenthesis$ (`main.tex:267,364-395`) | `Formula`, `ruleToForm`, `rulesToForm`, `formToRule`, `formToRules`, `formToRule_ruleToForm`, `ruleToForm_injective`, `formToRules_rulesToForm`, `Supports`, `Consequence`, `Valid`, `ValidConsequence` | Full 9-connective Figure 1 language, computable left-inverse of $\llbracket - \rrbracket$, and support/consequence clauses |
| §3 Extrinsic unpacking (`main.tex:289-294,307-312`) | `supports_andE_iff_schema`, `supports_orE_iff_schema` | Equivalence between the schematic extrinsic pattern and Figure 1's clauses for $\otimes$ and $\oplus$ |
| §3 Lottery elimination (`main.tex:317-324`) | `lottery_elim`, `supports_orE_of_orI`, `exists_orE_not_orI_basis1`, `exists_orE_not_orI_basis2` | $n$-ary extrinsic disjunction elimination and strict separation between $\lor$ and $\oplus$ over $\mathfrak{B}_1$ and $\mathfrak{B}_2$ |
| §3 Four negations & disjunctive syllogism (`main.tex:340-357`) | `not_supports_impI_botI`, `supports_impI_botE_iff`, `not_supports_of_impE_botI`, `intrinsic_disjunctive_syllogism`, `extrinsic_disjunctive_syllogism`, `extrinsic_disjunctive_syllogism_of_isExtrinsic` | Behaviour of $\phi \to \bot$, $\phi \to 0$, $\phi \multimap \bot$, and $\phi \multimap 0$ |
| §4 Conjunction collapse (`main.tex:441-443`) | `supports_of_atomic_closure`, `supports_andE_iff_andI` | Atomic closure for extrinsic formulae and collapse $\Vdash_{\mathscr{B}} \phi \otimes \psi \iff (\Vdash_{\mathscr{B}} \phi \land \Vdash_{\mathscr{B}} \psi)$ |
| §4 Intrinsic fragment & logic programming (`main.tex:438`) | `GoalFormula`, `GoalDerives`, `intrinsic_supports_iff_goalDerives`, `intrinsic_supports_basis1_iff_goalDerives`, `intrinsic_supports_basis2_iff_goalDerives`, `intrinsic_supports_basisOmega_iff_goalDerives`, `derivable_ipl_of_goalDerives` | Exact equivalence of intrinsic Figure 1 support with propositional hereditary Harrop proof search and soundness in `IPL` |
| §4 Extrinsic fragment over $\mathfrak{B}_1$ (`main.tex:440`) | `soundness_cpl_basis1`, `extrinsic_basis1_iff_cpl`, `extrinsic_basis1_valid_iff_cpl` | Soundness and completeness of the extrinsic fragment over $\mathfrak{B}_1$ for `CPL` (Sandqvist 2009) |
| §4 Extrinsic fragment over $\mathfrak{B}_2$ and $\mathfrak{B}_\omega$ (`main.tex:440`) | `soundness_ipl_extrinsic`, `extrinsic_basis2_iff_ipl`, `extrinsic_basis2_valid_iff_ipl`, `extrinsic_basisOmega_iff_ipl`, `extrinsic_basisOmega_valid_iff_ipl` | Soundness and completeness of the extrinsic fragment over $\mathfrak{B}_2$ and $\mathfrak{B}_\omega$ for `IPL` (Sandqvist 2015) |
| §4 Stafford's Logic over $\mathfrak{B}_1$ (`main.tex:446`) | `StaffordsLogic`, `ipl_subset_staffordsLogic`, `staffordsLogic_subset_cpl`, `atomic_dne_mem_staffordsLogic`, `piecha_principle_mem_staffordsLogic`, `piecha_principle_not_derivable_inql`, `lem_not_mem_staffordsLogic`, `generalizedKP_not_subset_staffordsLogic` | Hybrid $(\multimap, \land, \lor, 0)$ semantics over $\mathfrak{B}_1$: `IPL ⊊ StaffordsLogic ⊊ CPL` and strict incomparability with `InqL` (see Note 1) |
| §4 General Inquisitive Logic (`main.tex:446-450`) | `IsOrFree`, `GeneralizedKP`, `InqL`, `valid_generalizedKP_basisOmega`, `soundness_inql_basisOmega`, `exists_resolution_normal_form`, `hybridZero_basisOmega_valid_iff_inql`, `hybridZero_basisOmega_iff_inql` | Soundness and completeness of `InqL` for the hybrid $(\multimap, \land, \lor, 0)$ semantics over $\mathfrak{B}_\omega$ (see Notes 1 and 2) |
| Non-vacuity witnesses | `nonvacuity_witness_nat`, `nonvacuity_intrinsic_lp_nat` | Concrete intended-domain witnesses on `Atom := ℕ` |

## Formalization Notes

During formalization of the hybrid-system summary in Section 4 (`main.tex:446-450`, `arXiv:2503.05355v2`), two subtle points arise between the wording in `main.tex:446-450` and the formal definitions of Figure 1 (`main.tex:374-395`) and Section 2 (`main.tex:177-199,246-250`):

1. **Extrinsic $0$ vs. intrinsic $\bot$ in the hybrid fragment (`main.tex:446`, `arXiv:2503.05355v2`).**
   Section 4 (`main.tex:446`) describes the hybrid systems of Stafford et al. as using the connectives $\multimap, \land, \lor$, and $\bot$. Under Figure 1's clause $(\bot)$ (`main.tex:384`, where $\Vdash_{\mathscr{B}} \bot$ never holds), every base $\mathscr{B}$ in any basis closed under adding the zeroth-level rule $\infer{P}{}$ fails to support $P \multimap \bot$, and therefore vacuously supports $(P \multimap \bot) \multimap \bot$ (i.e. $\neg\neg P$). Since $\neg\neg P$ is not classically valid, it is derivable in neither `CPL`, Stafford's Logic, nor General Inquisitive Logic (`InqL`).
   - **Disproof theorem:** `Papers.arxiv_2503_05355.hybridBot_separates_from_cpl_and_inql` (built on `hybridBot_valid_double_neg_atom`, `not_derivable_cpl_double_neg_atom`, and `not_derivable_inql_double_neg_atom`), proved under standard Lean axioms.
   - **Sharp repair:** Interpreting falsum in the hybrid fragment by Figure 1's extrinsic unit $0$ (`ofPropHybridZero`, matching Stafford 2021) restores both Stafford's Logic over $\mathfrak{B}_1$ (`StaffordsLogic`, `ipl_subset_staffordsLogic`, `staffordsLogic_subset_cpl`) and General Inquisitive Logic over $\mathfrak{B}_\omega$ (`hybridZero_basisOmega_valid_iff_inql`, `hybridZero_basisOmega_iff_inql`).

2. **Unrestricted $\mathfrak{B}_2$ vs. $\mathfrak{B}_\omega$ for the generalized Kreisel–Putnam axiom (`main.tex:197-199,248,446-450`, `arXiv:2503.05355v2`).**
   Section 2 (`main.tex:197-199,248`) defines an atomic system as an arbitrary (possibly infinite) set of atomic rules and $\mathfrak{B}_2$ as all atomic systems of level at most $2$ (whose discharged hypotheses are zeroth-level rules by Definition 1, `main.tex:178-192`), while noting at `main.tex:252` that the simulation of $\mathfrak{B}_\omega$ inside $\mathfrak{B}_2$ relies on an indefinite supply of fresh atoms. Over unrestricted $\mathfrak{B}_2$ (which admits infinite atomic systems exhausting all fresh atoms), the generalized Kreisel–Putnam axiom schema
   $$\big(\chi \multimap (\phi \lor \psi)\big) \multimap \big((\chi \multimap \phi) \lor (\chi \multimap \psi)\big) \qquad (\chi \text{ is }\lor\text{-free})$$
   stated at `main.tex:446-450` fails even for the repaired $(\multimap, \land, \lor, 0)$ semantics whenever `Atom` has at least three distinct elements: taking $\mathscr{B}_0 = \{\infer{A}{} \mid A \notin \{x, y, z, p\}\}$ exhausts all fresh atoms, and the meet $\mathscr{B} = \overline{\mathscr{C}_1}^{\mathfrak{B}_2} \cap \overline{\mathscr{C}_2}^{\mathfrak{B}_2}$ of $\mathscr{C}_1 = \mathscr{B}_0 \cup \{x \Rightarrow y\}$ and $\mathscr{C}_2 = \mathscr{B}_0 \cup \{\infer{z}{}\}$ supports $\chi \multimap (\phi \lor \psi)$ while refuting $(\chi \multimap \phi) \lor (\chi \multimap \psi)$ for $\chi = (((x \multimap y) \multimap p) \land (z \multimap p)) \multimap p$ and finite disjunctions $\phi, \psi$ of canonical second-level rule formulae.
   - **Disproof theorems:** `Papers.arxiv_2503_05355.hybridZero_basis2_refutes_generalizedKP` and `Papers.arxiv_2503_05355.not_valid_basis2_generalizedKP` (with concrete witness in `nonvacuity_witness_nat`), proved under standard Lean axioms.
   - **Sharp repair:** Over $\mathfrak{B}_\omega$ (where arbitrary finite-level atomic rules are available without needing fresh activation atoms), the generalized Kreisel–Putnam schema is valid (`valid_generalizedKP_basisOmega`) and the hybrid $(\multimap, \land, \lor, 0)$ semantics is both sound and complete for General Inquisitive Logic (`hybridZero_basisOmega_valid_iff_inql`, `hybridZero_basisOmega_iff_inql`).
