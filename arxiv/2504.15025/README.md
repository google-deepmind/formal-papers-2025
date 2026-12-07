# Quantum Pseudoresources Imply Cryptography (`arXiv:2504.15025v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum pseudoresources imply cryptography* by Alex B. Grilo and
Álvaro Yángüez (`arXiv:2504.15025v1`, DOI: `10.62056/ahbngyl7s`), proving unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that efficiently samplable
families of quantum states exhibiting a gap in relative entropy of resource (or entanglement) yet
remaining computationally indistinguishable yield EPFI pairs and keyed canonical quantum
commitments, and establishing key-free distillation upper bounds for computationally locked
entanglement.

## Source & Attribution

- **Title**: *Quantum pseudoresources imply cryptography*
- **Author(s)**: Alex B. Grilo, Álvaro Yángüez
- **Copyright**: Copyright © 2025 Alex B. Grilo, Álvaro Yángüez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.15025v1 (`arXiv:2504.15025v1`); DOI: https://doi.org/10.62056/ahbngyl7s
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

Exported via [Papers/arxiv_2504_15025.lean](Papers/arxiv_2504_15025/) under
`namespace Papers.arxiv_2504_15025` (module directory `Papers/arxiv_2504_15025/`):

1. `QuantumInfo.lean` — base-2 binary and relative entropy, fidelity, product and separable
   states, entanglement entropy (Def. 2.3), partial traces, and Kronecker-power identities.
2. `QuantumInequalities.lean` — Holevo–Helstrom (Thm. 2.13), Uhlmann (Thm. 2.14), and
   Fannes–Audenaert (Lem. 2.15) with repairs and counterexample witnesses.
3. `RelativeEntropyResource.lean` — relative entropy of resource (Def. 4.1), resource
   variation `κ`, and Winter's continuity inequality (Lem. 2.16, Eq. (3)).
4. `RelativeEntropyEntanglement.lean` — relative entropy of entanglement `E_R`, Fekete
   regularisation `E_R^∞` (Def. 2.8), and Winter's continuity inequality for `E_R^∞` (Lem. 2.17).
5. `EntanglementBellBounds.lean` — separable Bell-overlap bound and `E_R(Φ^{⊗ m}) = m`.
6. `LOCC.lean` — finite-round LOCC channels (Def. 2.1), closure properties, data processing for
   `E_R` and trace distance, and `F(Γ(Φ^{⊗ c}), Φ^{⊗ d}) ≤ 2^c / 2^d`.
7. `LOCCCircuit.lean` — gate-level circuit descriptions of LOCC maps (Def. 2.2), classical key
   attachment (`keyedInputState`), deferred-measurement wire maps, and `EfficientLOCCFamily`.
8. `LOCCDeferred.lean` — exact deferred-measurement unitary simulation showing
   `Tr_{trash}(U (ρ ⊗ |0⟩⟨0|) U†) = C.apply ρ` for every `LOCCCircuit`.
9. `EntanglementMeasures.lean` — exact LOCC state teleportation, one-shot and asymptotic IID
   entanglement cost and distillable entanglement (Defs. 2.4–2.7), and extremality
   `E_D^∞ ≤ E_R^∞ ≤ E_C^∞`.
10. `ComputationalEntanglement.lean` — unkeyed and uniform keyed computational one-shot
    entanglement measures (Defs. 2.9–2.12), asymptotic computational measures `Ê_D^∞` and `Ê_C^∞`,
    and the relaxation `d - c ≤ E_R^∞(ϕ) - E_R^∞(ψ)`.
11. `QuantumCrypto.lean` — uniform QPT state generators, non-uniform QPT distinguishers with
    quantum advice, canonical and keyed quantum commitments (Defs. 2.18–2.20, Eqs. (4)–(6)), EFI and
    EPFI pairs (Defs. 3.1–3.2), and Theorem 3.3 (`epfi_implies_quantum_commitment`).
12. `Pseudoresources.lean` — quantum resource theories, free operations, `η`-gap pseudoresources
    (Def. 4.2), Theorem 4.3 (`pseudoresource_implies_epfi`), and Remark 4.4
    (`asymptotically_continuous_monotone_implies_epfi`).
13. `Pseudoentanglement.lean` — pure (Def. 5.1, Theorem 5.2, Remark 5.3) and
    mixed (Def. 5.4, Corollary 5.5) pseudoentanglement imply EPFI pairs.
14. `BellDistinguisher.lean` — polynomial-size non-uniform QPT distinguisher wrapping any
    `EfficientLOCCFamily` and Bell-basis uncomputation (`acceptProb = F(Γ(ρ), Φ^{⊗ d})`).
15. `LockedEntanglement.lean` — computationally locked entanglement (Def. 5.6), repaired
    Lemma 5.7 and Corollary 5.8, and counterexample witness for unrestricted `ε`.
16. `Witnesses.lean` — unconditional non-degenerate intended-domain witnesses covering separable
    vs. entangled states, `QuantumResourceTheory`, Hadamard+CNOT `QPTStateGenerator`,
    `KeyedQPTStateGenerator`, `NonUniformQPTDistinguisher`, `CanonicalQuantumCommitment`,
    interactive `LOCCCircuit`, and the tight extremality chain on `Φ⁺`.

## Formalized Definitions and Theorems

All declarations live in `namespace Papers.arxiv_2504_15025`.

| Source Item (`main.tex`, `arXiv:2504.15025v1`) | Lean Declaration(s) |
| :--- | :--- |
| Def. 2.1: LOCC map (`L230`) | `LOCCMap`, `LOCCMap.apply`, `LOCCMap.isDensityMatrix_apply`, `LOCCMap.isSeparable_apply` |
| Def. 2.2: LOCC circuit & efficient family (`L239`) | `LOCCCircuit`, `LOCCCircuit.toLOCCMap`, `LOCCCircuit.deferred_partialTrace_eq_apply`, `EfficientLOCCFamily` |
| Def. 2.3: Entanglement entropy (`L258`) | `entanglementEntropy`, `entanglementEntropy_pureState_eq_left`, `entanglementEntropy_bell` |
| Def. 2.4: One-shot entanglement cost (`L269`) | `oneShotEntanglementCost`, `oneShotEntanglementCost_le_clog`, `exists_loccMap_epr_apply_eq` |
| Def. 2.5: One-shot distillable entanglement (`L277`) | `oneShotDistillableEntanglement`, `oneShotDistillableEntanglement_le_div` |
| Def. 2.6: Asymptotic IID distillable entanglement (`L289`) | `asymptoticDistillableEntanglement`, `asymptoticDistillableEntanglement_le_regularisedRelativeEntropy` |
| Def. 2.7: Asymptotic IID entanglement cost (`L297`) | `asymptoticEntanglementCost`, `regularisedRelativeEntropy_le_asymptoticEntanglementCost`, `asymptoticEntanglementCost_inf_counterexample` |
| Def. 2.8: Regularised relative entropy of entanglement (`L309`) | `relativeEntropyOfEntanglement`, `regularisedRelativeEntropyOfEntanglement`, `tendsto_relativeEntropyOfEntanglement_bipartitePower_div` |
| Def. 2.9: Computational one-shot entanglement cost (`L322`) | `CompOneShotEntanglementCostLe` |
| Def. 2.10: Computational one-shot distillable entanglement (`L329`) | `CompOneShotDistillableEntanglementGe`, `KeyFreeCompOneShotDistillableEntanglementGe` |
| Def. 2.11: Uniform computational one-shot distillable entanglement (`L340`) | `UniformCompOneShotDistillableEntanglementGe`, `le_oneShotDistillableEntanglement_of_uniformComp` |
| Def. 2.12: Uniform computational one-shot entanglement cost (`L349`) | `UniformCompOneShotEntanglementCostLe`, `oneShotEntanglementCost_le_of_uniformComp` |
| Thm. 2.13: Holevo–Helstrom (`L361`, Eq. (1)) | `holevo_helstrom_upper`, `holevo_helstrom_attained`, `traceDistance_kroneckerPower_ge`, `holevoHelstrom_literal_counterexample` |
| Thm. 2.14: Uhlmann's theorem (`L368`) | `uhlmann_rootFidelity_le`, `uhlmann_rootFidelity_attained`, `uhlmann_fidelity_attained` |
| Lem. 2.15: Fannes–Audenaert inequality (`L372`, Eq. (2)) | `fannes_audenaert_bits`, `fannes_audenaert_nats`, `fannes_literal_counterexample_bits`, `fannes_literal_counterexample_nats` |
| Lem. 2.16: Winter's continuity for `R_rel` (`L384`, Eq. (3)) | `winter_relativeEntropyOfResource_continuity`, `winter_relativeEntropyOfResource_continuity_of_isCompact`, `winter_relativeEntropyOfResource_continuity_of_density` |
| Lem. 2.17: Winter's continuity for `E_R^∞` (`L399`) | `winter_regularisedRelativeEntropyOfEntanglement_continuity_min`, `winter_regularisedRelativeEntropyOfEntanglement_continuity` |
| Defs. 2.18–2.20: Canonical & keyed commitments (`L412–457`, Eqs. (4)–(6)) | `CanonicalQuantumCommitment`, `CanonicalQuantumCommitment.ComputationalHiding`, `CanonicalQuantumCommitment.HonestStatisticalBinding`, `KeyedCanonicalQuantumCommitment`, `KeyedCanonicalQuantumCommitment.KeyedHonestStatisticalBinding`, `KeyedCanonicalQuantumCommitment.KeyedComputationalHiding`, `KeyedCanonicalQuantumCommitment.honestStatisticalBinding_of_keyed` |
| Def. 3.1: EFI pair (`L467`) | `EFIPair`, `EFIPair.toEPFIPair` |
| Def. 3.2: EPFI pair (`L484`) | `EPFIPair` |
| Thm. 3.3: EPFI pairs imply quantum commitments (`L509`) | `epfi_implies_quantum_commitment` |
| Def. 4.1: Relative entropy of resource (`L561`) | `QuantumResourceTheory`, `QuantumResourceTheory.IsFreeOperation`, `relativeEntropyOfResource`, `resourceVariation` |
| Def. 4.2: `η`-gap pseudoresource (`L574`) | `Pseudoresource` |
| Thm. 4.3: Pseudoresources imply EPFI pairs (`L601`) | `pseudoresource_implies_epfi`, `pseudoresource_implies_epfi_of_polylog_dim`, `pseudoresource_implies_quantum_commitment` |
| Rem. 4.4: General asymptotically continuous monotones (`L620`) | `asymptotically_continuous_monotone_implies_epfi` |
| Def. 5.1: Pure `η`-gap pseudoentanglement (`L639`) | `PurePseudoentanglement` |
| Thm. 5.2 & Rem. 5.3: Pure pseudoentanglement implies EPFI (`L658, L695`) | `purePseudoentanglement_implies_epfi`, `purePseudoentanglement_implies_epfi_of_inv_poly`, `purePseudoentanglement_implies_epfi_of_subsystem_indist` |
| Def. 5.4: Mixed `η`-gap pseudoentanglement (`L710`) | `MixedPseudoentanglement`, `asymptotic_comp_gap_implies_regularisedRelativeEntropy_gap` |
| Cor. 5.5: Mixed pseudoentanglement implies EPFI (`L747`) | `mixedPseudoentanglement_implies_epfi`, `comp_entanglement_gap_implies_epfi` |
| Def. 5.6: Computationally locked entanglement (`L763`) | `ComputationallyLockedEntanglement`, `ComputationallyLockedEntanglement.state` |
| Lem. 5.7: Upper bound on key-free distillation from CLE (`L781`) | `cle_distillable_without_key_le`, `cle_distillable_without_key_le_of_negligible`, `cle_unrestricted_eps_counterexample` |
| Cor. 5.8: No key-free distillation when low-entangled ensemble is separable (`L789`) | `cle_separable_no_distillation_without_key`, `cle_separable_no_distillation_without_key_of_negligible`, `cle_unrestricted_eps_counterexample` |

## Formalization Notes

During formalization of `arXiv:2504.15025v1`, four minor statement inaccuracies in `main.tex` were
identified, witnessed by compiling counterexample theorems under standard Lean axioms, and paired
with the standard repaired statements needed by all downstream proofs:

1. **Multi-copy amplification exponent in Theorem 2.13 (Eq. (1), `main.tex:364`)**:
   Equation (1) states `Δ(ρ^{⊗ t}, σ^{⊗ t}) ≥ 1 - exp(-t Δ(ρ, σ) / 2)`, omitting the square on
   `Δ(ρ, σ)` from the Fuchs–van de Graaf / fidelity tensor-power bound. The literal formula fails
   already on single-qubit diagonal states `diag(1/2, 1/2)` and `diag(3/4, 1/4)` (`Δ = 1/4`) at
   `t = 20`, witnessed by `Papers.arxiv_2504_15025.holevoHelstrom_literal_counterexample`. The
   sharp inequality `Δ(ρ^{⊗ n}, σ^{⊗ n}) ≥ 1 - exp(-n Δ(ρ, σ)^2 / 2)` is proved in
   `Papers.arxiv_2504_15025.traceDistance_kroneckerPower_ge` and suffices for the polynomial-copy
   amplification in Theorem 3.3 (`epfi_implies_quantum_commitment`).
2. **Additive entropy term in Lemma 2.15 (Eq. (2), `main.tex:376`)**:
   Equation (2) states `|S(ρ) - S(σ)| ≤ 2 Δ log d + min{-Δ log Δ, 1/(2e)}`, whereas the classical
   Fannes–Audenaert / Audenaert inequality uses `Δ log(d - 1) + h₂(Δ)` (or `2 Δ log d - 2 Δ log(2 Δ)`
   for small `Δ`). At `d = 2` and `Δ = 1/8` (`ρ = |0⟩⟨0|`, `σ = diag(7/8, 1/8)`), the literal bound
   is strictly violated in both base-2 and natural logarithms, witnessed by
   `Papers.arxiv_2504_15025.fannes_literal_counterexample_bits` and
   `Papers.arxiv_2504_15025.fannes_literal_counterexample_nats`. The sharp Fannes–Audenaert
   inequality `|S(ρ) - S(σ)| ≤ Δ log₂(d - 1) + h₂(Δ)` is proved in
   `Papers.arxiv_2504_15025.fannes_audenaert_bits` (and `_nats`) and used to prove Theorem 5.2
   (`purePseudoentanglement_implies_epfi`).
3. **Infimum vs. supremum over `ε ∈ (0, 1]` in Definition 2.7 (`main.tex:301`) and `main.tex:734`**:
   The asymptotic IID entanglement cost `E_C^∞(ρ)` (and its computational counterpart `Ê_C^∞`) is
   written with `inf_{ε ∈ (0, 1]}` instead of `sup_{ε ∈ (0, 1]}`. Because any state has zero
   one-shot cost at `ε = 1` (`1 - F ≤ 1` holds trivially for every state), the literal infimum
   collapses identically to `0` even on the Bell state `Φ⁺`, contradicting `E_R^∞(Φ⁺) = 1 ≤ E_C^∞(Φ⁺)`;
   this is witnessed by `Papers.arxiv_2504_15025.asymptoticEntanglementCost_inf_counterexample`.
   Using the standard `sSup` over `ε ∈ (0, 1]` in `asymptoticEntanglementCost` (and
   `asymptoticCompEntanglementCost`) restores the full extremality chain
   `Ê_D^∞ ≤ E_D^∞ ≤ E_R^∞ ≤ E_C^∞ ≤ Ê_C^∞` and `E_C^∞(Φ⁺) = 1`.
4. **Error-regime condition on `ε` in Lemma 5.7 (`main.tex:781–787`) and Corollary 5.8 (`main.tex:789–792`)**:
   Definition 5.6 allows any `ε : ℕ → [0, 1]`. Without bounding `ε(λ)` away from `1/2`, the
   separable product state `|00⟩⟨00|` (with `ϕ = ψ`, `c = 0 < d = 1`, and `ε = 1/2`) satisfies every
   condition of Definition 5.6 and Corollary 5.8 yet allows key-free identity LOCC to distill
   `d = 1 > c` EPR pair (`1 - F(|00⟩⟨00|, Φ⁺) = 1/2 ≤ ε`), witnessed by
   `Papers.arxiv_2504_15025.cle_unrestricted_eps_counterexample`. Requiring the intended
   inverse-polynomial gap `1/2 - ε(λ) - √(ε(λ)) ≥ 1/poly(λ)` (for Lemma 5.7) or
   `1/2 - ε(λ) ≥ 1/poly(λ)` (for Corollary 5.8) — in particular any negligible `ε(λ)` — yields the
   repaired bounds `Papers.arxiv_2504_15025.cle_distillable_without_key_le`,
   `Papers.arxiv_2504_15025.cle_distillable_without_key_le_of_negligible`,
   `Papers.arxiv_2504_15025.cle_separable_no_distillation_without_key`, and
   `Papers.arxiv_2504_15025.cle_separable_no_distillation_without_key_of_negligible`.

## Upstream Library Reuse

This formalization builds directly on canonical definitions and theorems from `Mathlib`, `TauCeti`,
and `CslibFrontier`, including:
- `CslibFrontier.Foundations.Quantum.DensityMatrix.{FidelityTraceDistance,Holevo,Pure,RelativeEntropy,RelativeEntropyConvexity,RelativeEntropyDataProcessing,RelativeEntropyDomination,TraceDistanceDataProcessing}` (`IsDensityMatrix`, `traceDistance`, `vonNeumannEntropy`, `relativeEntropy`, `POVM`, joint convexity, data processing, and Fuchs–van de Graaf)
- `CslibFrontier.Foundations.Quantum.Bell` (`maxEntangled`, `bell`)
- `CslibFrontier.Computability.Circuit.Quantum.{Classical,Parallel,Uniform}` (`GateCode`, `Circuit.ofCodes`, `Circuit.matrix`, `PlacedGate.mapWires`)
- `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.{List,Nat}` (`ComputableInPolyTime`)
- `CslibFrontier.Crypto.Negligible.{Basic,InversePolynomial}` (`Negligible`, `not_negligible_of_frequently_inv_le`)
- `TauCeti.Analysis.Convex.Caratheodory` (`IsCompact.convexHull`), `TauCeti.Analysis.InnerProductSpace.CourantFischer` (`LinearMap.IsSymmetric.eigenvalue_mono`), `TauCeti.Analysis.Matrix.Entropy`, and `TauCeti.LinearAlgebra.Matrix.Kronecker.Power` (`Matrix.kroneckerPower`)
