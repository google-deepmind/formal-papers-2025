# Homomorphic Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the **Hault** protocol (homomorphic-encryption-based vaults for anonymous,
auditable balances on VM-enabled blockchains) from Xavier Salleras, *Homomorphic Encryption-based
Vaults for Anonymous Balances on VM-enabled Blockchains* (`arXiv:2511.17842`). All results are
proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Homomorphic Encryption-based Vaults for Anonymous Balances on VM-enabled Blockchains*
- **Author(s)**: Xavier Salleras
- **Copyright**: Copyright © 2025 Xavier Salleras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17842 (`arXiv:2511.17842v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2511_17842`, re-exported via the root module
`Papers.arxiv_2511_17842` (`Papers/arxiv_2511_17842.lean`):

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2511_17842.Curve` | §§2.1, 2.3 | Prime-order elliptic curve subgroups on Mathlib's `WeierstrassCurve.Affine.Point`, `CheckPoint` (Def. 1), `MapHomomorphic` (Def. 3), `LSB_b` (Def. 4), `MapRecoverable` (Def. 5). |
| `Papers.arxiv_2511_17842.ElGamal` | §2.2 | EC-ElGamal encryption/decryption (Def. 2), instantiation of `Cslib.Crypto.elGamalExplicitCoinPKE`, decryption correctness, additive/subtractive homomorphism, zero-randomness transparency. |
| `Papers.arxiv_2511_17842.Notes` | §3.3 | Hault notes `(v_enc, V_enc)`, homomorphic note aggregation, plaintext recovery, balance consistency (`v • G = Dec_{sk}(V_enc)`). |
| `Papers.arxiv_2511_17842.Circuit` | §3.5 | 14-constraint transfer ZK circuit relation `TransferCircuitSatisfies`, sharp modular no-underflow bound `2 ^ (b + 1) - 1 ≤ r` + counterexample, note consistency, mint & force-transfer soundness, ciphertext binding, honest prover completeness. |
| `Papers.arxiv_2511_17842.Protocol` | §§3.1–3.2, 3.4 | ZK verifier interface (`IsSound`, `IsComplete`), allowlist & vault state invariants (`VaultState.Valid`, `NativeBacked`), initial state, allowlist management, Protocol 1 transfer soundness, supply conservation & completeness. |
| `Papers.arxiv_2511_17842.Extensions` | §§3.6, 3.7, 5 | Minting (§3.6), auditor force transfers (§3.7), native deposits & withdrawals (§5), and multi-step operational semantics (`VaultTrace`) with trace-level invariance, supply conservation, and native collateral backing. |
| `Papers.arxiv_2511_17842.Security` | §4 | Completeness, soundness (allowlist, secret-key authorization, no inflation), balance integrity, double-spending & replay resistance (+ zero-amount/zero-randomness replay boundary), readability, non-malleability, and computational IND-CPA & DLOG reductions under DDH via `CslibFrontier.Crypto.Computational.ElGamal`. |
| `Papers.arxiv_2511_17842.Witness` | Non-vacuity & sharpness | Concrete prime-order curve `E_7 / F_7 : y^2 = x^3 + 3` (`r = 13`, `b = 2`) full 3-party lifecycle witness (`addUser → deposit → transfer → forceTransfer → withdraw`), concrete zero-amount replay witness on `E_7 / F_7`, and end-to-end modular-underflow counterexample on `E_5 / F_5 : y^2 = x^3 + 3x + 3` (`r = 5`, `b = 2`). |

## Upstream Reuse

- **Mathlib**: `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point` (`WeierstrassCurve`,
  `IsElliptic`, `toAffine.Point` `AddCommGroup`) and `Mathlib.Algebra.Module.ZMod`
  (`AddCommGroup.zmodModule` giving `Module (ZMod r) (SubgroupPoint S)`).
- **CslibFrontier**:
  - `CslibFrontier.Crypto.Computational.ElGamal.ExplicitCoin`:
    `Cslib.Crypto.elGamalExplicitCoinPKE` and `elGamalExplicitCoinPKEWith_correct` directly back
    `ecElGamalPKE` and `ecElGamalPKE_correct`.
  - `CslibFrontier.Crypto.Computational.ElGamal.ProbComp`:
    `PrimeOrderGroupFamily`, `DDH`, `DDH.indcpaOn_elGamalEncryptProb`, and `DDH.discreteLog`
    directly back `security_homomorphic_indcpaOn_of_ddh`, `security_homomorphic_indcpa_of_ddh`,
    `security_recoverable_indcpa_of_ddh`, and `security_dlog_of_ddh`.

## Formalized Results (Source-to-Lean Map)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2511_17842` |
| :--- | :--- |
| §2.1 Prime-order elliptic curve subgroup (`main.tex:157-169`) | `EllipticSubgroup`, `SubgroupPoint`, `EllipticSubgroup.smul_genPoint_bijective` |
| Definition 1: `CheckPoint` (`main.tex:171-180`) | `checkPoint`, `checkPoint_some_eq_true_iff`, `checkPoint_pointToOption_eq_true_iff`, `checkPoint_of_subgroupPoint_ne_zero`, `checkPoint_eq_true_iff_mem_subgroup` |
| Definition 2: EC-ElGamal `Enc`, `Dec` (`main.tex:184-205`) | `Ciphertext`, `publicKey`, `ecElGamalPKE`, `ecElGamalPKE_correct`, `enc`, `dec`, `dec_enc` |
| §2.2 Additive homomorphism (`main.tex:206-225`) | `enc_add`, `enc_neg`, `enc_sub`, `enc_sum`, `dec_enc_sub`, `dec_list_sum` |
| Definition 3: `MapHomomorphic` (`main.tex:229-236`) | `mapHomomorphic`, `mapHomomorphic_injective`, `mapHomomorphic_bijective`, `mapHomomorphic_natCast_eq_iff` |
| Definition 4: `LSB_b` (`main.tex:238-246`) | `lsb`, `lsb_some`, `lsb_lt` |
| Definition 5: `MapRecoverable` (`main.tex:248-257`) | `IsRecoverablePoint`, `RecoverableMap`, `RecoverableMap.apply_ne_zero`, `RecoverableMap.lsb_apply` |
| §3.3 Hault notes & balance aggregation (`main.tex:296-324`) | `Note`, `Note.IsConsistent`, `Note.IsValid`, `aggregateHomomorphic`, `aggregatePlaintext`, `aggregate_balance_consistency` |
| §3.5 Transfer ZK circuit (`main.tex:403-467`) | `PublicInputs`, `PrivateInputs`, `TransferCircuitSatisfies`, `no_modular_underflow`, `modular_underflow_counterexample`, `TransferCircuitSatisfies.balance_eq`, `senderNewNote_isConsistent`, `recipientNote_isConsistent`, `senderAuditNewNote_isConsistent`, `recipientAuditNote_isConsistent`, `honestTransfer_satisfies` |
| §§3.1–3.2, 3.4 Protocol 1 (`main.tex:267-295,325-393`) | `ZKVerifier`, `VaultState`, `VaultState.Valid`, `initialState_valid`, `addUser_preserves_valid`, `removeUser_preserves_valid`, `TransferGuard`, `transferNext`, `transfer_preserves_valid`, `transfer_completeness` |
| §3.6 Minting (`main.tex:469-484`) | `MintGuard`, `mintNext`, `mint_preserves_valid`, `mint_completeness`, `TransferCircuitSatisfies.mint_transparent_amount_eq` |
| §3.7 Force Transfers (`main.tex:487-498`) | `ForceTransferGuard`, `forceTransferNext`, `forceTransfer_preserves_valid`, `forceTransfer_completeness`, `TransferCircuitSatisfies.force_transfer_sweeps_all` |
| §5 Deposits & Withdrawals (`main.tex:538-547`) | `DepositGuard`, `depositNext`, `deposit_preserves_valid`, `deposit_completeness`, `WithdrawGuard`, `withdrawNext`, `withdraw_preserves_valid`, `withdraw_completeness`, `VaultTrace`, `trace_preserves_valid`, `trace_supply_conservation`, `trace_native_backed` |
| §4 Security Discussion (`main.tex:501-536`) | `security_completeness_transfer`, `security_soundness_unallowed_rejected`, `security_soundness_authorization`, `security_soundness_no_inflation`, `security_balance_integrity`, `security_double_spend_replay_rejected`, `security_no_double_spend_cumulative`, `security_readability`, `security_non_malleability_{WEncB,VEncANew,WEncD,replay}`, `security_homomorphic_indcpaOn_of_ddh`, `security_homomorphic_indcpa_of_ddh`, `security_recoverable_indcpa_of_ddh`, `security_dlog_of_ddh` |
| Concrete elliptic-curve witnesses | `witness_full_lifecycle`, `underflow_circuit_counterexample`, `zero_amount_replay_counterexample` |

## Formalization Notes

1. **Sharp parameter bound preventing modular underflow in the transfer circuit (`main.tex:450-455`, `arXiv:2511.17842`)**:
   Section 3.5 computes $v^{\mathrm{new}} = v^{\mathrm{old}} - w$ in $\mathbb{F}_r$ while bounding
   each of $v^{\mathrm{old}}, w, v^{\mathrm{new}}$ to $[0, 2^b)$. Over $\mathbb{F}_r$, those range
   checks prevent modular wrap-around if and only if $2^{b+1} - 1 \le r$: when
   $2^b \le r < 2^{b+1} - 1$, a sender can satisfy all circuit constraints while spending more than
   $v^{\mathrm{old}}$ and wrapping to a positive balance $v^{\mathrm{new}} < 2^b$. We formalize
   this with the algebraic counterexample
   `Papers.arxiv_2511_17842.modular_underflow_counterexample`, the unconditional elliptic-curve
   circuit counterexample `Papers.arxiv_2511_17842.underflow_circuit_counterexample` on
   $E_5/\mathbb{F}_5 : y^2 = x^3 + 3x + 3$ ($r = 5, b = 2$, spending $w = 3$ from
   $v^{\mathrm{old}} = 0$ to obtain $v^{\mathrm{new}} = 2$), and the sharp sufficient condition
   `2 ^ (b + 1) - 1 ≤ r` in `Papers.arxiv_2511_17842.no_modular_underflow` and all downstream
   balance-integrity and supply-conservation theorems. For the paper's Baby JubJub parameters
   ($r \approx 2^{251}$, $b = 64$), $2^{65} - 1 \le r$ holds with wide margin.

2. **Zero-amount / zero-randomness boundary in replay rejection (`main.tex:535`, `arXiv:2511.17842`)**:
   Section 4 argues that a transfer proof cannot be replayed because updating the sender's balance
   changes $V_{\mathrm{enc}_A}^{\mathrm{old}}$ to $V_{\mathrm{enc}_A}^{\mathrm{new}}$. When a
   transfer moves $w = 0$ with zero ElGamal blinding randomness $r_{W_A} = 0$, however,
   $V_{\mathrm{enc}_A}^{\mathrm{new}} = V_{\mathrm{enc}_A}^{\mathrm{old}} - \mathrm{Enc}_{pk_A}(0; 0) = V_{\mathrm{enc}_A}^{\mathrm{old}}$,
   so the identical proof passes `TransferGuard` again on the post-transfer state. We record this
   boundary via `Papers.arxiv_2511_17842.replay_VEncA_eq_of_zero_amount_zero_rand`,
   `Papers.arxiv_2511_17842.replay_accepted_of_zero_amount_zero_rand`, and the unconditional
   concrete witness `Papers.arxiv_2511_17842.zero_amount_replay_counterexample` on $E_7/\mathbb{F}_7$,
   and prove the sharp replay-rejection theorem
   `Papers.arxiv_2511_17842.security_double_spend_replay_rejected` (and
   `Papers.arxiv_2511_17842.security_non_malleability_replay`) under the exact non-degeneracy
   condition $w \neq 0 \lor r_{W_A} \neq 0$.

## Modeling Scope

- **Cyclic $r$-torsion**: `CheckPoint` (`main.tex:177`) checks $r \cdot P = \mathcal{O}$ to certify
  $P \in \mathbb{G}$; the equivalence with $P \in \langle G \rangle$ holds under the standard
  cofactor-coprime assumption `EllipticSubgroup.HasUniquePrimeSubgroup` ($E(\mathbb{F}_q)[r] = \mathbb{G}$,
  satisfied by Baby JubJub and all prime-order curves).
- **Auditor public inputs & state synchronization**: Following Protocol 1 Step 5 (`main.tex:386`)
  and the circuit equations (`main.tex:462`), `PublicInputs` includes the auditor's new balance
  ciphertexts `vEncDNew` and `VEncDNew`, and `forceTransferNext` clears both `notes target` and
  `auditNotes target` so auditor balances remain synchronized with user balances.
- **Aggregate supply cap**: Minting and deposit transitions carry `st.totalSupply + w < r` so the
  sum of plaintext balances remains strictly below the subgroup order `r` without modulo-`r`
  wrap-around.
