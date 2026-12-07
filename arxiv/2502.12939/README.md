# Logic and Computation through the Lens of Semirings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Logic and Computation through the Lens of Semirings"* (`arXiv:2502.12939v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or megatheorem axioms.

## Source & Attribution

- **Title**: *Logic and Computation through the Lens of Semirings*
- **Author(s)**: Timon Barlag, Nicolas Fröhlich, Teemu Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura Strieker
- **Copyright**: © 2025 Timon Barlag, Nicolas Fröhlich, Teemu Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, and Laura Strieker
- **Source**: https://arxiv.org/abs/2502.12939v1 (`arXiv:2502.12939v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all sections and compiled mathematical results of `arXiv:2502.12939v1` in `namespace Papers.arxiv_2502_12939` under [Papers/arxiv_2502_12939/](Papers/arxiv_2502_12939/):

1. **Semirings, `BSS_K` Machines & `K`-Turing Machines** (`Semirings`, `BSSMachine`, `BSSFlow`, `GapNormalForm`, `GapNormalFormInv`, `KTuringMachine`, `KTMFlow`, `FlowProg`, `KTMProg`, `KTuringSimOps`, `KTuringSimStep`, `KTuringSimExpand`, `KTuringSimCompact`, `KTuringSim`, `BSSToKTM`, `FoldedKTM`):
   - Commutative/ordered/positive semirings, Boolean semiring `𝔹`, tropical semirings, `BSS_K` machines over `K_* := ℤ →₀ K`, complexity classes `P_K` and `PSPACE_K`, gap normal form (`prop:gap`), `K`-TMs supporting any input alphabet `Σ ⊆ (Γ \ {b}) ∪ K` (defaulting to `Σ = K` for `lemma:turing` and Section 3 encodings), and full step-for-step `BSS_K` simulation of `K`-TMs (`lemma:turing`) plus reverse `BSS_K`-to-`K`-TM simulation and subroutine folding.
2. **Semiring First-Order Logic & Domain-Size Decoding** (`SemiringFO`, `SemiringFOExt`, `DecodeSize`):
   - Semiring `FO(O)` and `FO(O, F)` semantics, homomorphism functoriality, positive-semiring support equivalence (`equivprop`), Boolean comparison elimination (`model-defining` repair + unrestricted counterexample), natural-number separation examples, tropical flight-network example (`fig:air`), `enc(π)` encoding (`def:enc`), and `O(log (|enc(π)| + 2))` domain-size decoding (`lem:decode_A_size`).
3. **Model Checking for `FO_K(O)`** (`ModelCheckingEnc`, `ModelCheckingOps`, `SymProg`, `ModelCheckingDecode`, `ModelCheckingHdrVal`, `ModelCheckingHdrFull`, `ModelCheckingPacket`, `ModelCheckingEnv`, `ModelCheckingPiVal`, `ModelCheckingPiArith`, `ModelCheckingPiMul`, `ModelCheckingSplice`, `ModelCheckingFormVal`, `ModelCheckingFormStep`, `ModelCheckingLookup`, `ModelCheckingVarCopy`, `ModelCheckingEqCmp`, `ModelCheckingEq`, `ModelCheckingValStep`, `ModelCheckingValExp`, `ModelCheckingValPos`, `ModelCheckingVal`, `ModelCheckingRelPow`, `ModelCheckingRelOff`, `ModelCheckingIdxOps`, `ModelCheckingIdxMul`, `ModelCheckingIdx`, `ModelCheckingEvalDefs`, `ModelCheckingEvalDescend`, `ModelCheckingEvalStep`, `ModelCheckingLoop`, `ModelCheckingAlgo`, `ModelCheckingExtOps`, `ModelCheckingExtCall`, `ModelCheckingExtArith`, `ModelCheckingExtSub`, `ModelCheckingExtCmp`, `ModelCheckingExtEval`, `ModelCheckingExt`, `ModelChecking`):
   - Explicit-stack `K`-TM and `BSS_K` evaluation of `FO(O)` in time `O(n² · |φ| · (max m 1)^{|φ|})` and space `O(n + |φ| · m)` (Section 3 Theorem), Corollary 1 diagonalization disproof for unrestricted `Arb_K` plus Repairs 1 and 2 (`FO_K(O) ⊆ PSPACE_K` and `FO_K(O, PolySpaceArb) ⊆ PSPACE_K`), Corollary 2 (`FOKMCFixed ∈ P_K`), and Corollary 3 (`FOKMC ∈ PSPACE_K`).
4. **Circuit Characterisation of `FO_K(O, Arb_K)`** (`ArithmeticCircuits`, `LayeredTreeNodes`, `CircuitDirectionOne`, `CircuitDirectionTwo`, `CircuitCharacterization`):
   - Arithmetic circuits over semirings reusing `Cslib.Computability.Circuit.{Basic,Depth}` and `CslibFrontier.Computability.Circuit.{FanIn,Formula}`, tree-unfolding (`lem:circ_trees`), and both directions of Theorem `thm:fo_aco` (`FO_K(O, Arb_K) = FAC⁰_K[O]`), together with the nested-comparison necessity witness.

## Formalization Notes

During formalization of `arXiv:2502.12939v1`, four literal statements in the compiled source required explicit clarifying hypotheses or sharp repairs; for each, both a compiling counterexample/disproof theorem under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) and the sharp repaired theorem are included in the package. We also record two input-encoding and domain-nonemptiness conventions below.

1. **Boolean comparison elimination (`main.tex:970-980`, `arXiv:2502.12939v1`)**:
   - In the compiled text of `main.tex:975-980`, the restriction to *model-defining* Boolean interpretations appears only in a commented-out line (`main.tex:971`), leaving the printed proposition quantified over arbitrary `𝔹`-interpretations. Over unrestricted `𝔹`-interpretations, pure `FO` evaluation is monotone in `π`, whereas `(∀ x P(x)) = (∀ x (x ≠ x))` is non-monotone and therefore not `𝔹`-equivalent to any pure `FO` formula.
   - **Disproof**: `Papers.arxiv_2502_12939.not_fo_equiv_fo_full_bool_unrestricted` (`SemiringFO.lean`).
   - **Sharp repair**: `Papers.arxiv_2502_12939.fo_equiv_fo_full_bool_of_modelDefining` (`SemiringFO.lean`), proving `𝔹`-equivalence of `FO(=, ≠, ≤, ≰)` and pure `FO` on all model-defining `𝔹`-interpretations.

2. **Logarithmic-time domain-size decoding (`lem:decode_A_size`, `main.tex:1028-1038`, `arXiv:2502.12939v1`)**:
   - The stated lemma does not explicitly mention that the finite relational vocabulary `τ` must be nonempty and that the semiring `K` must carry an order-reflecting embedding `ℕ ↪ K` supporting `≤`-branching. For the empty vocabulary (`τ.numRels = 0`), `|enc(π)| = 0` for every domain size `|A|`, so no `BSS_K` machine can recover `|A|` from `enc(π)`.
   - **Disproof / counterexample**: `Papers.arxiv_2502_12939.encLength_eq_zero_of_numRels_zero` and `Papers.arxiv_2502_12939.not_exists_bss_decode_size_of_numRels_zero` (`DecodeSize.lean`).
   - **Sharp repair**: `Papers.arxiv_2502_12939.lem_decode_A_size` and `lem_decode_A_size_orderedRing` (`DecodeSize.lean`), proving `O(log (|enc(π)| + 2))` time and space decoding for every nonempty `τ` over any ordered semiring `(K, ≤)` with an order-reflecting `ℕ ↪ K`.

3. **Inclusion `FO_K(O, F) ⊆ PSPACE_K` (Section 3 Corollary 1, `main.tex:1245-1248`, `arXiv:2502.12939v1`)**:
   - Section 3 Corollary 1 states `FO_K(O, F) ⊆ PSPACE_K` without restricting the built-in family `F ⊆ Arb_K`. Because `Arb_K` allows arbitrary (possibly uncomputable) functions on every domain size `m`, over any countable nontrivial commutative semiring `K` a diagonalization over all `BSS_K` machines yields an unnested 0-ary built-in sentence in `FO_K(O, Arb_K)` that is not computable by any `BSS_K` machine (even with unbounded time and space).
   - **Disproof**: `Papers.arxiv_2502_12939.exists_mem_FOK_arb_not_bssComputable` (`ModelChecking.lean`).
   - **Sharp repairs (valid for every finite relational vocabulary `τ`)**:
     - Repair 1 (`F = ∅`): `Papers.arxiv_2502_12939.corollary1_repair_empty_builtIn` (`ModelChecking.lean`) / `fok_empty_builtIn_bssPolySpaceComputable` (`ModelCheckingExt.lean`).
     - Repair 2 (`F = PolySpaceArb K bo`, polynomial-space computable built-ins): `Papers.arxiv_2502_12939.corollary1_repair_polySpace_builtIn` (`ModelChecking.lean`) / `fok_polySpaceBuiltIn_bssPolySpaceComputable` (`ModelCheckingExt.lean`), plus the total all-of-`K^*` theorem `fok_polySpaceBuiltIn_bssPolySpaceComputable_of_zero_off` (`ModelCheckingExt.lean`) when every symbol in `τ` has positive arity and `f` vanishes off valid encoding lengths.

4. **Comparison nesting in Theorem `thm:fo_aco` (`main.tex:817` and `main.tex:1274-1288`, `arXiv:2502.12939v1`)**:
   - The literal BNF grammar at `main.tex:817` introduces comparison atoms `ψ ∘ θ` only on comparison-free subformulas `ψ, θ ∈ FO`, whereas the proof of `FAC⁰_K[O] ⊆ FO_K(O, Arb_K)` at `main.tex:1825-1855` inductively composes arbitrary comparison gates, producing nested comparisons. Over `ℕ` with `O = {=}`, the depth-2 `FAC⁰_ℕ[{=}]` function `[x₀ ≠ x₁] = [[x₀ = x₁] = 0]` cannot be expressed by any unnested `FO_ℕ({=}, Arb_ℕ)` sentence.
   - **Disproof**: `Papers.arxiv_2502_12939.neqFirstTwoNat_mem_fac0_eq` and `exists_fac0_not_unnested_fo` (`CircuitCharacterization.lean`).
   - **Sharp repair**: Allowing general comparison nesting in `FOExtFormula` yields the exact bidirectional characterization `Papers.arxiv_2502_12939.fo_arb_eq_fac0` (`CircuitCharacterization.lean`) over any commutative semiring `K` and any finite relational vocabulary `τ`, together with the total all-of-`K^*` equivalence `Papers.arxiv_2502_12939.fo_arb_eq_fac0_of_zero_off` whenever every relation symbol has positive arity and `f` vanishes off valid encoding lengths.

5. **Domain nonemptiness & unary-tally headers in Section 3 (`main.tex:1170-1262`, `arXiv:2502.12939v1`)**:
   - In Section 3 model checking, `encodeMCInput` and `encodeFixedMCInput` encode `(m, τ, s, φ)` using unary-tally indices in a 5-bit `{0, 1}` prefix header followed literally by `encodeInterpFin τ π`, and require nonempty domains `0 < m`. As shown by `Papers.arxiv_2502_12939.not_exists_modelChecking_at_empty_domain` (`ModelChecking.lean`), when `m = 0` and `τ` contains a `0`-ary relation symbol, `enc(π) = []` collapses distinct `K`-interpretations so no `BSS_K` machine can recover `evalFOPartial` from `encodeMCInput` at `m = 0`.
   - On standard canonically indexed inputs (`x < |φ|`) and nonempty vocabularies (`2m ≤ |enc(π)|`), unary-tally headers are linearly bounded by binary header encodings and preserve `P_K` and `PSPACE_K`, whereas unary headers exceed binary length for adversarially sparse variable indices (`x = 2^k`) or empty vocabularies (`τ.numRels = 0`, where `|enc(π)| = 0` and binary `m` makes Algorithm 1's own `|A|`-fold quantifier loops exponential in `log m`).
   - Likewise, following `main.tex:1132`, `InFOKOnVocab` characterizes functions `f : K^* → K` via their values on all valid `K`-interpretation encodings `encodeInterpFin τ π` (since `f` is unconstrained off valid encoding lengths unless explicitly assumed to vanish there as in `fok_polySpaceBuiltIn_bssPolySpaceComputable_of_zero_off` and `fo_arb_eq_fac0_of_zero_off`).

## Theorem Coverage Table

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Defs (`262-377`, `def:BSSK`), Ex (`358`) | `BSSMachine`, `inputMap`, `outputMap`, `example_outputMap_nat`, `BSSMachine.InPK`, `BSSMachine.InPSPACEK` | `BSSMachine.lean` |
| Prop `prop:gap` (`400`) | `prop_gap_forward`, `prop_gap_reverse` | `GapNormalForm.lean`, `GapNormalFormInv.lean` |
| Def `def:KTM` (`558`) | `KTuringMachine`, `KTuringMachine.ComputesSigmaInTimeAndSpace`, `KTuringMachine.ComputesInTimeAndSpace` | `KTuringMachine.lean` |
| Lemma `lemma:turing` (`642`) | `exists_bss_simulating_ktm`, `lemma_turing`, `ktm_inPK`, `ktm_inPSPACEK` | `KTuringSim.lean` |
| Defs (`665-735`, `def_arith_circ`) & Lemma `lem:circ_trees` (`742`) | `SemiringCircuit`, `InFAC0With`, `LayeredTree`, `exists_layeredTree_family_of_mem_FAC0With` | `ArithmeticCircuits.lean` |
| Defs (`812-876`, `interpretation`), Ex (`924`, `fig:air`) | `FOFormula`, `FOFormula.eval`, `IsModelDefining`, `flightNetworkInterp`, `flightNetwork_direct_shorter_two_hop` | `SemiringFO.lean` |
| Prop (`886`, `950`), Prop `equivprop` (`957`) | `eval_map_ringHom`, `eval_canonicalTruthInterp_eq_one_iff`, `eval_eq_zero_iff_xiHom` | `SemiringFO.lean` |
| Prop (`975`, Note #1) & Ex (`982`) | `not_fo_equiv_fo_full_bool_unrestricted`, `fo_equiv_fo_full_bool_of_modelDefining`, `not_fo_equiv_nat_examples` | `SemiringFO.lean` |
| Def `def:enc` (`1011`) & Lemma `lem:decode_A_size` (`1028`, Note #2) | `encodeInterpFin`, `encLength`, `encLength_eq_zero_of_numRels_zero`, `not_exists_bss_decode_size_of_numRels_zero`, `lem_decode_A_size`, `lem_decode_A_size_orderedRing` | `SemiringFO.lean`, `DecodeSize.lean` |
| Defs (`1046-1148`) | `FOExtFormula`, `InFOKOnVocab`, `InUnnestedFOKOnVocab`, `FOKMC`, `FOKMCFixed` | `SemiringFOExt.lean`, `ModelCheckingEnc.lean` |
| Section 3 Theorem (`1187`, Alg. `1211`, Note #5) | `modelChecking_ktm_time_space`, `modelChecking_bss_time_space`, `evalMCProg_halts_valid`, `not_exists_modelChecking_at_empty_domain` | `ModelChecking.lean`, `ModelCheckingAlgo.lean` |
| Section 3 Corollary 1 (`1245`, Note #3) | `exists_mem_FOK_arb_not_bssComputable`, `corollary1_repair_empty_builtIn`, `corollary1_repair_polySpace_builtIn`, `fok_polySpaceBuiltIn_bssPolySpaceComputable_of_zero_off` | `ModelChecking.lean`, `ModelCheckingExt.lean` |
| Section 3 Corollary 2 (`1253`) | `fokMCFixed_inPK`, `fixedMCProg_computes_FOKMCFixed` | `ModelChecking.lean`, `ModelCheckingAlgo.lean` |
| Section 3 Corollary 3 (`1260`) | `fokMC_inPSPACEK`, `decideMCProg_computes_FOKMC` | `ModelChecking.lean`, `ModelCheckingAlgo.lean` |
| Theorem `thm:fo_aco` (`1274`, Note #4) | `fo_arb_eq_fac0`, `fo_arb_eq_fac0_of_zero_off`, `neqFirstTwoNat_mem_fac0_eq`, `exists_fac0_not_unnested_fo` | `CircuitCharacterization.lean` |
| Non-vacuity witnesses | `witness_ordered_nat`, `witness_unordered_bool`, `witness_tropical_flightNetwork` | `ModelChecking.lean` |
