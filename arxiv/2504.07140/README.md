# Secure Text Mail Encryption with Generative Adversarial Networks (`arXiv:2504.07140`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical encryption model, logical-gate reversibility analysis,
key-space scaling, irreversible deletion properties, password complexity classes, and
information-theoretic secrecy analysis from Alexej Schelle, *"Secure Text Mail Encryption with
Generative Adversarial Networks"* (`arXiv:2504.07140`, DOI `10.32604/jihpp.2025.067510`), proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
`Mathlib` and `Cslib`.

## Source & Attribution

- **Title**: *Secure Text Mail Encryption with Generative Adversarial Networks*
- **Author(s)**: Alexej Schelle
- **Copyright**: Copyright © 2025 Alexej Schelle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07140 (`arXiv:2504.07140v2`); DOI: https://doi.org/10.32604/jihpp.2025.067510
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Organization

The source preprint presents its cryptosystem through display equations (Eqs. (1)–(4)), Table I,
and prose claims in Sections II–III without numbered theorem environments. Empirical runtime
timings, email transmission case studies, and Python/Java integration remarks (Sections III–IV)
are outside formal proof scope; all mathematical definitions, equations, gate properties,
reversibility/irreversibility claims, key-space counts, password classes, and information-theoretic
secrecy characterizations are formalized in `namespace Papers.arxiv_2504_07140`:

- `Papers/arxiv_2504_07140.lean`: root umbrella re-exporting all submodules.
- `Papers/arxiv_2504_07140/Defs.lean`: core definitions for Eq. (1) (`binaryValue`,
  `standardBinaryValue`, `complexKeyMap`), Table I logical gates (`gateAnd`, `gateOr`, `gateNor`,
  `gateXor`, `gateNotPair`), $N$-bit `NOT`-gate circuits (`wireNot`, `evalNotCircuit`,
  `notCircuitMask`, `notCircuitEquiv`), Eq. (4) (`ganRelativeRef`, `ganOp`), Eqs. (2)–(3)
  componentwise character/text encryption and decryption (`encryptChar`, `decryptChar`,
  `encryptText`, `decryptText`, `encryptWithCircuit`, `decryptWithCircuit`, and 0-indexed
  `standardEncryptChar`, `standardDecryptChar`, `standardEncryptText`, `standardDecryptText`),
  and Section III password complexity classes (`IsSpecialChar`, `IsClass1Password`,
  `IsClass2Password`, `IsClass3Password`, `IsMostSecurePassword`).
- `Papers/arxiv_2504_07140/EncodingAndGates.lean`: binary encoding injectivity, range, and parity
  (`standardBinaryEquiv`, `binaryValue_even`, `binaryValue_injective`, `range_binaryValue`,
  `complexKeyMap_injective`), exact Table I truth-table verification (`tableI_and`, `tableI_or`,
  `tableI_nor`, `tableI_xor`, `tableI_notPair`) and bridge to `Cslib.Circuits.Boolean.interpretation`
  (`zmod2EquivBool_gateAnd`, `zmod2EquivBool_gateOr`, `zmod2EquivBool_wireNot`), irreversibility of
  2-to-1 and width-reducing gates (`not_injective_of_binaryGate`, `gateAnd_not_injective`,
  `gateOr_not_injective`, `gateNor_not_injective`, `gateXor_not_injective`,
  `not_injective_of_bitReduction`, `pairwiseGateLayer_not_injective`), reversibility of pairwise
  `NOT`, fixed-operand `XOR`, and `CNOT` (`gateNotPair_bijective`, `gateXor_fixed_right_bijective`,
  `cnot_bijective`), and `NOT`-gate circuit algebra (`evalNotCircuit_bijective`,
  `evalNotCircuit_append`, `evalNotCircuit_comm`, `existsUnique_dynamicKey_zero_deviation`,
  `unique_key_recovery_iff_bijective`, `ncard_range_evalNotCircuit`).
- `Papers/arxiv_2504_07140/EncryptionAndSecurity.lean`: exact modular arithmetic and round-trip
  invertibility of Eqs. (2)–(3) (`encryptChar_val`, `encryptChar_val_eq_re`, `decryptChar_eq_emod`,
  `decryptChar_encryptChar`, `encryptChar_decryptChar`, `decryptWithCircuit_encryptWithCircuit`,
  `decryptWithNotCircuit_encryptWithNotCircuit`), Eq. (1)–(2) parity preservation and secrecy
  obstruction (`encryptChar_val_mod_two`, `ganShiftEncScheme_not_perfectlySecret_of_even`),
  key-space scaling (`card_totalKeySpace`, `ncard_sharedNotCircuit_dynamicKeys`,
  `ncard_sharedNotCircuit_lt_totalKeySpace`, `ncard_perCharNotCircuit_dynamicKeys`), irreversible
  text deletion ambiguity (`irreversible_decryption_ambiguous`,
  `irreversible_bitReduction_ambiguous`), `Cslib.Crypto.Protocols.PerfectSecrecy` analysis
  (`knownCircuitEncScheme_not_perfectlySecret`,
  `sharedNotCircuitEncScheme_not_perfectlySecret_of_card_lt`,
  `perCharNotCircuitEncScheme_ciphertextDist`, `perCharNotCircuitEncScheme_perfectlySecret`),
  password composition (`isMostSecurePassword_append`), and intended-domain witnesses
  (`witness_mostSecurePassword`, `witness_ascii_8bit_summary`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2504_07140` |
| :--- | :--- |
| Eq. (1) (`main.tex:88-92`): $m(G, R) = \sum_{j=1}^N a_j 2^j + i \sum_{j=1}^N b_j 2^j$ | `binaryValue`, `complexKeyMap`, `binaryValue_even`, `binaryValue_injective`, `range_binaryValue`, `complexKeyMap_injective` |
| Table I (`main.tex:138-153`): `AND`, `OR`, `NOR`, `XOR`, pairwise `NOT` | `gateAnd`, `gateOr`, `gateNor`, `gateXor`, `gateNotPair`, `tableI_and`, `tableI_or`, `tableI_nor`, `tableI_xor`, `tableI_notPair`, `not_injective_of_binaryGate`, `gateNotPair_bijective` |
| Sec. II / Fig. 2 / Sec. III (`main.tex:96-99, 105-107, 184-186`): reversible $L$-gate `NOT` circuits and zero-deviation convergence | `wireNot`, `evalNotCircuit`, `notCircuitMask`, `notCircuitEquiv`, `evalNotCircuit_eq_add_mask`, `evalNotCircuit_bijective`, `existsUnique_dynamicKey_zero_deviation`, `unique_key_recovery_iff_bijective`, `ncard_range_evalNotCircuit` |
| Eq. (4) (`main.tex:127-134`): $(G, R') = \mathrm{GAN}_c(G, R)$ | `ganRelativeRef`, `ganOp`, `ganRelativeRef_eq_zero_iff` |
| Eqs. (2)–(3) (`main.tex:115-134`): modular shift encryption and decryption | `encryptChar`, `decryptChar`, `encryptText`, `decryptText`, `encryptWithCircuit`, `decryptWithCircuit`, `encryptChar_val`, `encryptChar_val_eq_re`, `decryptChar_eq_emod`, `decryptWithCircuit_encryptWithCircuit` |
| Fig. 2 / Sec. II (`main.tex:108-109, 115, 236-238`): key space $2^{M \times N}$ vs. hidden circuit | `card_totalKeySpace`, `ncard_sharedNotCircuit_dynamicKeys`, `ncard_sharedNotCircuit_lt_totalKeySpace`, `ncard_perCharNotCircuit_dynamicKeys`, `knownCircuitEncScheme_not_perfectlySecret`, `sharedNotCircuitEncScheme_not_perfectlySecret_of_card_lt`, `perCharNotCircuitEncScheme_perfectlySecret` |
| Sec. III (`main.tex:212-216`): irreversible text deletion | `not_injective_of_bitReduction`, `pairwiseGateLayer_not_injective`, `irreversible_decryption_ambiguous`, `irreversible_bitReduction_ambiguous` |
| Sec. III (`main.tex:202-210`): password complexity classes 1–3 | `IsSpecialChar`, `IsClass1Password`, `IsClass2Password`, `IsClass3Password`, `IsMostSecurePassword`, `isMostSecurePassword_append`, `witness_mostSecurePassword` |

## Upstream `Cslib` & `Mathlib` Declarations Used

- `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.CiphertextIndist`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, and Shannon's key-space theorem `EncScheme.perfectlySecret_keySpace_ge` (`Cslib.Crypto.Protocols.PerfectSecrecy.Basic`).
- `Cslib.Probability.PMF.uniformOfFintype`, `uniformOfFintype_apply`, `uniformOfFintype_map_equiv`, `uniformOfFintype_prod` (`Cslib.Probability.PMF`).
- `Cslib.Circuits.Boolean.Op`, `Cslib.Circuits.Boolean.interpretation` (`Cslib.Computability.Circuit.Boolean.Basic`).
- `ZMod`, `Complex`, `PMF`, `Fintype`, and `Set.ncard` from `Mathlib`.

## Formalization Notes

All notes below pertain to the source paper `main.tex` (`arXiv:2504.07140v2`)
and are backed by compiling Lean 4 theorems under standard Lean axioms:

1. **Coordinate domain in Eq. (1) (`main.tex:91`)**: The text writes $a_j, b_j \in \mathbb{Z}_2^N$
   alongside $G, R \in \mathbb{Z}_2^N$ and $G = [a_1, \dots, a_N]$, $R = [b_1, \dots, b_N]$. Each
   bit coordinate $a_j, b_j$ takes values in $\mathbb{Z}_2$, which is used in `binaryValue` and
   `complexKeyMap`.
2. **Parity preservation of the 1-indexed binary sum (`main.tex:89, 120`)**: Because Eq. (1) sums
   $a_j 2^j$ from $j = 1$ to $N$ (starting at $2^1 = 2$ rather than $2^0 = 1$), every output
   `binaryValue G` is even (`binaryValue_even`) and ranges over `{0, 2, ..., 2 ^ (N + 1) - 2}`
   (`range_binaryValue`). Consequently, whenever the alphabet size $K$ is even (such as ASCII
   $K = 128$ or byte-level UTF-8 $K = 256$), Eq. (2) strictly preserves the parity of every
   plaintext code (`encryptChar_val_mod_two`), and `ganShiftEncScheme` cannot satisfy perfect
   secrecy under any key distribution (`ganShiftEncScheme_not_perfectlySecret_of_even`). Replacing
   the 1-indexed sum by the 0-indexed `standardBinaryValue` ($\sum_{j=0}^{N-1} a_j 2^j$) removes
   this parity restriction and yields perfect secrecy when $K \mid 2^N$ under independent uniform
   per-character masks (`perCharNotCircuitEncScheme_perfectlySecret`).
3. **Shared vs. per-character `NOT`-gate circuits and key-space scaling (`main.tex:105-109, 115`)**:
   Every sequential circuit of $L$ logical `NOT` gates on $N$ wires reduces to coordinatewise
   addition of a single $N$-bit mask (`evalNotCircuit_eq_add_mask`), so only $2^N$ distinct circuit
   maps exist regardless of $L$ (`ncard_range_evalNotCircuit`). While the full space of $M$ binary
   $N$-bit keys has size $2^{M \cdot N}$ (`card_totalKeySpace`), reusing a single `NOT`-gate
   circuit across all $M$ characters restricts the candidate dynamic-key sequences compatible with
   transmitted public reference keys $R$ to exact cardinality $2^N$
   (`ncard_sharedNotCircuit_dynamicKeys`, strictly smaller than $2^{M \cdot N}$ for $M \ge 2,
   N \ge 1$ by `ncard_sharedNotCircuit_lt_totalKeySpace`). In the corresponding `Cslib` encryption
   scheme `sharedNotCircuitEncScheme`, Shannon's key-space bound rules out perfect secrecy whenever
   $2^N < K^M$ (`sharedNotCircuitEncScheme_not_perfectlySecret_of_card_lt`), whereas choosing
   independent per-character `NOT`-gate masks restores both the $2^{M \cdot N}$ space
   (`ncard_perCharNotCircuit_dynamicKeys`) and perfect secrecy when $K \mid 2^N$
   (`perCharNotCircuitEncScheme_perfectlySecret`).
4. **Parenthesization and key-recovery formulation in Eqs. (2)–(4) (`main.tex:120, 125, 130`)**:
   Eqs. (2) and (3) contain unbalanced parentheses and use modular subtraction; we formalize the
   arithmetic canonically in `ZMod K` and prove exact correspondence with `Nat.mod`
   (`encryptChar_val`) and Euclidean `Int.emod` (`decryptChar_eq_emod`). Because Eq. (4) writes
   $(G, R') = \mathrm{GAN}_c(G, R)$ without specifying a concrete neural training rule, we model
   the circuit relation via the deviation operator `ganRelativeRef circuit G R = circuit G + R`
   (matching the zero-deviation criterion of `main.tex:107, 185`) and model receiver-side recovery
   from transmitted reference keys via a bijective circuit `e` (`encryptWithCircuit`,
   `decryptWithCircuit`, and `unique_key_recovery_iff_bijective`).
5. **2-to-1 vs. fixed-operand `XOR` (`main.tex:98, 138-153, 213`)**: As a 2-to-1 Boolean gate
   matching Table I, `gateXor` is irreversible (`gateXor_not_injective`); by contrast, fixing the
   second operand (`gateXor_fixed_right_bijective`) or retaining one input wire (`cnot_bijective`)
   yields a bijective involution.
