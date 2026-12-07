# The Complexity of Computing Second Solutions

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2025.43`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of *The Complexity of Computing Second Solutions* (LIPIcs MFCS 2025, `doi:10.4230/LIPIcs.MFCS.2025.43`).

## Source & Attribution

- **Title**: *The Complexity of Computing Second Solutions*
- **Author(s)**: Fabian Egidy, Christian Glaßer, and Fynn Godau
- **Copyright**: Copyright © Fabian Egidy, Christian Glaßer, and Fynn Godau (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2025-43`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.43; LIPIcs MFCS 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The formalization covers all definitions, propositions, lemmas, examples, main theorems, corollaries, and machine-level remarks in Sections 2–4 of the paper, grounded directly in upstream `Cslib.Complexity` (`NP`, `P`, `FNP`, `FPSearch`, `TFNP`, `SolvesSearch`, `PolyTimeReducible`, `PolyTimeInvertibleOneOneReducible`, `Paddable`, `SAT`, `divisorSearch`) and `Turing.MultiTapeCTM` (`ComputableInPolyTime`, `MultiTapeCTM`, `Checker.checkBinary`, `acceptCount`, `GuessMachine`, `PartialDecoder`). Every theorem verified on genuine complexity-theoretic carriers (`List Bool → List Bool → Prop`, `Set (List Bool)`, and finite-state polynomial-time `MultiTapeCTM`s).

## Upstream Declarations Reused

* [`Cslib.Complexity.FNP`](https://github.com/cslib-community/cslib-frontier), [`Cslib.Complexity.FPSearch`](https://github.com/cslib-community/cslib-frontier), [`Cslib.Complexity.TFNP`](https://github.com/cslib-community/cslib-frontier), [`Cslib.Complexity.SolvesSearch`](https://github.com/cslib-community/cslib-frontier), and [`Cslib.Complexity.searchDomain`](https://github.com/cslib-community/cslib-frontier) from `CslibFrontier.Computability.Complexity.Classes.TFNP`.
* [`Cslib.Complexity.PolyTimeReducible`](https://github.com/cslib-community/cslib-frontier) and [`Cslib.Complexity.PolyTimeInvertibleOneOneReducible`](https://github.com/cslib-community/cslib-frontier) from `CslibFrontier.Computability.Complexity.Reduction` and `CslibFrontier.Computability.Complexity.Reduction.Isomorphism.SchroederBernstein`.
* [`Cslib.Complexity.Paddable`](https://github.com/cslib-community/cslib-frontier) from `CslibFrontier.Computability.Complexity.Reduction.Isomorphism.Paddable`.
* [`Cslib.Complexity.SAT`](https://github.com/cslib-community/cslib-frontier), [`Cslib.Complexity.SAT.pad`](https://github.com/cslib-community/cslib-frontier), and [`Cslib.Complexity.SAT.verifier`](https://github.com/cslib-community/cslib-frontier) from `CslibFrontier.Computability.Complexity.Problems.SAT.{PolyTime,Paddable}`.
* [`Cslib.Complexity.divisorSearch`](https://github.com/cslib-community/cslib-frontier) and [`Cslib.Complexity.setOf_composite_mem_P`](https://github.com/cslib-community/cslib-frontier) from `CslibFrontier.Computability.Complexity.Classes.TFNP.SelfReducibility`.
* [`Turing.MultiTapeCTM`](https://github.com/cslib-community/cslib-frontier), [`Turing.MultiTapeCTM.Checker.checkBinary`](https://github.com/cslib-community/cslib-frontier), and [`Turing.MultiTapeCTM.GuessMachine`](https://github.com/cslib-community/cslib-frontier) from `CslibFrontier.Computability.Machines.Turing.MultiTape.Counting*`.

## Module Architecture

| Module | File | Contents |
| :--- | :--- | :--- |
| Umbrella | `Papers/lipics_mfcs_2025_43.lean` | Public re-export of all 8 submodules. |
| Preliminaries | [Defs.lean](Papers/lipics_mfcs_2025_43/Defs.lean) | Definitions 2.1–2.9: partial inverses, refinements, `FNP`/`TFNP`, `≤ₘ`, `≤_{1-T}^p`, `≤_T^p` (plus transitivity), search degrees, `f_[n]`, `f_[n]t`, and `FNP`/`TFNP` closure. |
| 1-Paddability | [OnePaddable.lean](Papers/lipics_mfcs_2025_43/OnePaddable.lean) | Definition 3.1, Proposition 3.2, Definition 3.3, Proposition 3.4, Proposition 3.5 (`Σ* \ {[]}`), and Proposition 3.6 (`padDomainRel`). |
| Construction `α` | [Construction.lean](Papers/lipics_mfcs_2025_43/Construction.lean) | `FPSearch` closure under `≤_T^p`/`≤_{1-T}^p`, `decodeFirstSol`, Definition 4.4 (`padZero`/`padOne`), Definition 4.1 (`alphaRel`), Lemma 4.2, and Example 4.3 (`totalDivisorSearch`). |
| Construction `β` | [Beta.lean](Papers/lipics_mfcs_2025_43/Beta.lean) | Definition 4.5 (`betaRel`), Theorem 4.6 (1)–(4), Corollary 4.8, Corollary 4.9, and Corollary 4.11 (`TFNP` transfer included). |
| Degrees & Witnesses | [Degrees.lean](Papers/lipics_mfcs_2025_43/Degrees.lean) | Corollary 4.12 (all four degree classes coincide), counterexamples for unguarded `≤ₘ` claims, and joint non-vacuity witness on `wordSAT` and `divisorSearchBits`. |
| Binary Trace Maps | [BinaryTraceMaps.lean](Papers/lipics_mfcs_2025_43/BinaryTraceMaps.lean) | Definition 2.10 (`machinePathSearch`), exact `acceptCount` cardinality correspondence, and polynomial-time binary trace maps (`extractBinaryBits`, `fillBinaryCert`). |
| Machine Traces | [MachineTraces.lean](Papers/lipics_mfcs_2025_43/MachineTraces.lean) | Trace-preserving `MultiTapeCTM` combinators and parsimonious verifier-to-machine compilation (`exists_verifier_trace_machine`). |
| Machine Interpretations | [Machines.lean](Papers/lipics_mfcs_2025_43/Machines.lean) | Bijection degree preservation, Definition 2.11 (`exists_machineOfSearch`), Remark 4.7, `remark_4_7_3_counterexample`, and Remark 4.10. |

## Source-to-Lean Index

| Paper Item (`paper.md`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition 2.1 (`paper.md:80`) | [`IsPartialInverse`](Papers/lipics_mfcs_2025_43/Defs.lean#L59-L60), [`IsTotalPartialInverse`](Papers/lipics_mfcs_2025_43/Defs.lean#L63-L64), [`PolyTimeInvertible`](Papers/lipics_mfcs_2025_43/Defs.lean#L88-L91), [`PartialPolyTimeInvertible`](Papers/lipics_mfcs_2025_43/Defs.lean#L96-L100) | Plus `range_mem_P_of_totalPartialInverse`. |
| Definitions 2.2–2.7 (`paper.md:89-116`) | [`SearchRel`](Papers/lipics_mfcs_2025_43/Defs.lean#L114), [`IsRefinement`](Papers/lipics_mfcs_2025_43/Defs.lean#L121-L122), [`dom`](Papers/lipics_mfcs_2025_43/Defs.lean#L141), [`FNPClass`](Papers/lipics_mfcs_2025_43/Defs.lean#L144), [`TFNPClass`](Papers/lipics_mfcs_2025_43/Defs.lean#L147), [`ManyOneEquiv`](Papers/lipics_mfcs_2025_43/Defs.lean#L159-L160), [`eq_univ_of_manyOneReducible_univ`](Papers/lipics_mfcs_2025_43/Defs.lean#L176-L179) | Directly aliases `Cslib.Complexity` definitions. |
| Definition 2.8 (`paper.md:118-126`) | [`OneTuringSearchReducible`](Papers/lipics_mfcs_2025_43/Defs.lean#L205-L210), [`OneTuringSearchEquiv`](Papers/lipics_mfcs_2025_43/Defs.lean#L213-L214), [`TuringSearchReducible`](Papers/lipics_mfcs_2025_43/Defs.lean#L218-L222), [`OneTuringSearchReducible.trans`](Papers/lipics_mfcs_2025_43/Defs.lean#L398-L440), [`SharesDegreeStructure`](Papers/lipics_mfcs_2025_43/Defs.lean#L239-L240) | Full composability (`trans`) via bounded oracle query substitution. |
| Definition 2.9 (`paper.md:132-142`) | [`additionalSolution`](Papers/lipics_mfcs_2025_43/Defs.lean#L674-L677), [`totalAdditionalSolution`](Papers/lipics_mfcs_2025_43/Defs.lean#L681-L686), [`additionalSolution_mem_FNP`](Papers/lipics_mfcs_2025_43/Defs.lean#L689-L767), [`totalAdditionalSolution_mem_FNP`](Papers/lipics_mfcs_2025_43/Defs.lean#L770-L889), [`totalAdditionalSolution_mem_TFNP`](Papers/lipics_mfcs_2025_43/Defs.lean#L893-L904) | Strict list encoding via `PartialDecoder`. |
| Definition 2.10 (`paper.md:148-150`) | [`machinePathSearch`](Papers/lipics_mfcs_2025_43/BinaryTraceMaps.lean#L58-L61), [`machinePathSearch_mem_FNP`](Papers/lipics_mfcs_2025_43/BinaryTraceMaps.lean#L65-L85), [`acceptCount_eq_card_machinePathSearch`](Papers/lipics_mfcs_2025_43/BinaryTraceMaps.lean#L89-L105) | Binary path certificates on `MultiTapeCTM`. |
| Definition 2.11 (`paper.md:151-153`) | [`exists_machineOfSearch`](Papers/lipics_mfcs_2025_43/Machines.lean#L367-L590) | Constructs parsimonious `MultiTapeCTM` preserving `dom`, `1-T` degree, `g_[1]`, and exact `acceptCount`. |
| Definition 3.1 & Proposition 3.2 (`paper.md:161-171`) | [`IsOnePaddable`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L65-L66), [`IsOnePaddableVia.range_mem_P`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L69-L72), [`isOnePaddable_iff_polyTimeInvertibleOneOneReducible`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L132-L135) | Connects partial and total polynomial-time inverses. |
| Definition 3.3 & Propositions 3.4–3.5 (`paper.md:177-199`) | [`IsPaddable`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L141-L148), [`isOnePaddable_of_isPaddable`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L199-L201), [`exists_onePaddable_not_paddable`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L255-L258) | Connects to upstream `Cslib.Complexity.Paddable`. |
| Proposition 3.6 (`paper.md:206`) | [`padDomainRel`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L264-L267), [`exists_onePaddable_in_degree`](Papers/lipics_mfcs_2025_43/OnePaddable.lean#L378-L382) | 1-paddable representative in every nonempty `FNP` degree. |
| Definition 4.1 & Lemma 4.2 (`paper.md:244-256`) | [`alphaRel`](Papers/lipics_mfcs_2025_43/Construction.lean#L518-L521), [`lemma_4_2_1`](Papers/lipics_mfcs_2025_43/Construction.lean#L636-L650), [`lemma_4_2_2`](Papers/lipics_mfcs_2025_43/Construction.lean#L655-L732), [`lemma_4_2_3`](Papers/lipics_mfcs_2025_43/Construction.lean#L736-L882) | Exact nonemptiness and non-universality guards on `dom B` in `lemma_4_2_2`. |
| Example 4.3 (`paper.md:260`) | [`totalDivisorSearch`](Papers/lipics_mfcs_2025_43/Construction.lean#L887-L888), [`example_4_3`](Papers/lipics_mfcs_2025_43/Construction.lean#L938-L996) | Prime-divisor search collapse if `Pr ≤_{1-T}^p α(Pr, ∅)`. |
| Definition 4.4 (`paper.md:266-275`) | [`padZero`](Papers/lipics_mfcs_2025_43/Construction.lean#L350-L351), [`padOne`](Papers/lipics_mfcs_2025_43/Construction.lean#L354-L355), [`invZero`](Papers/lipics_mfcs_2025_43/Construction.lean#L358-L360), [`invOne`](Papers/lipics_mfcs_2025_43/Construction.lean#L363-L365), [`range_padZero_union_padOne_union_singleton_nil`](Papers/lipics_mfcs_2025_43/Construction.lean#L493-L508) | Disjoint partition of `ran(p)`. |
| Definition 4.5 & Theorem 4.6 (`paper.md:283-297`) | [`betaRel`](Papers/lipics_mfcs_2025_43/Beta.lean#L51-L56), [`theorem_4_6`](Papers/lipics_mfcs_2025_43/Beta.lean#L684-L693) | Parts (1)–(4) proved separately and combined, with sharp guards on `(dom B)` in part (3). |
| Remark 4.7 (`paper.md:360-367`) | [`remark_4_7`](Papers/lipics_mfcs_2025_43/Machines.lean#L605-L650) | Machine-level theorem via `exists_machineOfSearch` and `theorem_4_6`. |
| Corollary 4.8 (`paper.md:371`) | [`corollary_4_8`](Papers/lipics_mfcs_2025_43/Beta.lean#L697-L704) | Realizing any `B ∈ FNP` as `C_[1]` on a 1-paddable `X ∈ NP`. |
| Corollary 4.9 (`paper.md:378`) | [`corollary_4_9`](Papers/lipics_mfcs_2025_43/Beta.lean#L709-L734) | Proved directly via `totalAdditionalSolution_mem_TFNP`. |
| Remark 4.10 (`paper.md:388`) | [`remark_4_10`](Papers/lipics_mfcs_2025_43/Machines.lean#L667-L774) | Every accepted input has `≥ 2` accepting paths and `(f_M)_[1]t ∈ TFNP`. |
| Corollary 4.11 (`paper.md:396-405`) | [`corollary_4_11`](Papers/lipics_mfcs_2025_43/Beta.lean#L754-L767), [`corollary_4_11_tfnp`](Papers/lipics_mfcs_2025_43/Beta.lean#L772-L782) | Also includes unguarded parts (1), (2), (4) in `corollary_4_11_124`. |
| Corollary 4.12 (`paper.md:415-420`) | [`corollary_4_12`](Papers/lipics_mfcs_2025_43/Degrees.lean#L138-L164) | Equivalence of degree structures for all four classes (also valid for `dom A = ∅`). |
| Joint non-vacuity witness | [`joint_nonvacuity_witness`](Papers/lipics_mfcs_2025_43/Degrees.lean#L389-L415) | Simultaneously inhabits `wordSAT`, `divisorSearchBits`, and `totalDivisorSearch`. |

## Formalization Notes

1. **Many-one domain equivalence when `dom(B) = Σ*` or `dom(B) = ∅` (`Lemma 4.2 (2)`, `Theorem 4.6 (3)`, `Remark 4.7 (3)`, `Corollary 4.11 (3)`)**:
   The unguarded claims assert `dom(α(A, B)_[1]) ≡ₘ dom(B)`, `dom(β(A, B)_[1]) ≡ₘ dom(B)`, and `dom(C_[1]) ≡ₘ dom(B)` under only `B ≠ ∅`. As already observed in the paper's inline note after Definition 2.7 (`B = Σ* ∧ A ≤ₘ B → A = Σ*`), any language `L` many-one reducible to `Σ*` must equal `Σ*`. However, for every `C ∈ FNP` and `n ≥ 1`, invalid tuple encodings and witnesses exceeding `C`'s polynomial length bound fail to belong to `dom(C_[n])`, so `dom(C_[n]) ≠ Σ*` ([`Papers.lipics_mfcs_2025_43.not_dom_additionalSolution_eq_univ`](Papers/lipics_mfcs_2025_43/Degrees.lean#L171-L184)). Therefore, when `B ∈ TFNP` (so `dom(B) = Σ*`), the reduction `dom(·_[1]) ≤ₘ dom(B)` fails, and likewise at the machine level `dom((f_M)_[1]) ≡ₘ Σ*` fails for every polynomial-time counting machine `M`. Conversely, when `dom(B) = ∅` (and `(dom A).Nonempty`), `dom(β(A, B)_[1])` remains nonempty on witness tuples outside `ran(p₀)` (e.g., `⟨[], [0]⟩`), so no many-one reduction into `∅` exists.
   In the formalization, `lemma_4_2_2`, `theorem_4_6_3`, `corollary_4_11`, and `remark_4_7` carry the sharp nontriviality guards `(dom B).Nonempty` and `(dom B)ᶜ.Nonempty`, alongside explicit counterexamples under all remaining hypotheses:
   - [`Papers.lipics_mfcs_2025_43.lemma_4_2_2_counterexample`](Papers/lipics_mfcs_2025_43/Degrees.lean#L199-L209)
   - [`Papers.lipics_mfcs_2025_43.theorem_4_6_3_counterexample`](Papers/lipics_mfcs_2025_43/Degrees.lean#L213-L223)
   - [`Papers.lipics_mfcs_2025_43.theorem_4_6_3_empty_B_counterexample`](Papers/lipics_mfcs_2025_43/Degrees.lean#L241-L263)
   - [`Papers.lipics_mfcs_2025_43.corollary_4_11_3_counterexample`](Papers/lipics_mfcs_2025_43/Degrees.lean#L227-L236)
   - [`Papers.lipics_mfcs_2025_43.remark_4_7_3_counterexample`](Papers/lipics_mfcs_2025_43/Machines.lean#L655-L660)

2. **Proof of `Corollary 4.9` (`paper.md:378-386`)**:
   The statement `B ∈ TFNP → β(A, B)_[1]t ∈ TFNP` holds without modification, although the source proof invokes the unguarded equivalence `dom(β(A, B)_[1]) ≡ₘ dom(B) = Σ*` noted above. Instead of routing through many-one equivalence of `dom(β(A, B)_[1])`, [`Papers.lipics_mfcs_2025_43.corollary_4_9`](Papers/lipics_mfcs_2025_43/Beta.lean#L709-L734) establishes totality directly via [`Papers.lipics_mfcs_2025_43.totalAdditionalSolution_mem_TFNP`](Papers/lipics_mfcs_2025_43/Defs.lean#L893-L904) by constructing an explicit second solution on every valid first-solution instance of `β(A, B)`.

3. **Nonemptiness hypothesis `B ≠ ∅` on `Lemma 4.2`, `Theorem 4.6 (1), (2), (4)`, and `Example 4.3` (`paper.md:252, 260, 293`)**:
   Neither `dom(α(A, B)) = dom(A)`, `α(A, B)_[1] ≡_{1-T}^p B`, nor `Theorem 4.6 (1), (2), (4)` requires `B ≠ ∅`; similarly `Corollary 4.12` holds for all `A ∈ FNP` including `dom(A) = ∅` ([`Papers.lipics_mfcs_2025_43.exists_secondSolution_in_degree`](Papers/lipics_mfcs_2025_43/Degrees.lean#L124-L133)). The Lean statements omit unnecessary nonemptiness hypotheses on `B` except where required for many-one domain equivalence.

4. **Minor notation typo in Definition 2.1 (`paper.md:83`)**:
   The second branch of the piecewise definition of $f^{-1}(y)$ reads $y \notin \operatorname{ran}(p)$ rather than $y \notin \operatorname{ran}(f)$; [`Papers.lipics_mfcs_2025_43.IsPartialInverse`](Papers/lipics_mfcs_2025_43/Defs.lean#L59-L60) uses $f$.
