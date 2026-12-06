module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Nishino, Kazumasa Omote, Keita
   Emura, "A Smart Contract-based Non-Transferable Signature Verification System using
   Nominative Signatures", arXiv:2506.17504, https://arxiv.org/abs/2506.17504. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind

/-!
# Nominative Signatures and Smart Contract Verification System

Formalization of Sections 2, 3, and 4 of Nishino, Omote, and Emura,
*"A Smart Contract-based Non-Transferable Signature Verification System using Nominative
Signatures"* (`arXiv:2506.17504`).

## Main definitions

* `Papers.arxiv_2506_17504.EcdsaScheme` and `RecoverableSignatureScheme`: Section 2 syntax
  (`main.tex:197-206`) built on `Cslib.Crypto.Signature.Scheme`.
* `Papers.arxiv_2506_17504.NominativeSignatureScheme` and `InteractiveNominativeScheme`:
  Definition 1 syntax of convertible nominative signatures (`main.tex:212-237`), with
  correctness (`NominativeSignatureScheme.Correct`) and security experiments
  (`invisibilityAdvantage`, `unforgeabilityExperiment`, `maliciousSignerExperiment`,
  `ProtocolNonTransferable`, `main.tex:254-270`).
* `Papers.arxiv_2506_17504.ContractConfig`, `ContractState`, `advancePaymentStep`,
  `storeNominativeSig`, and `executeInvestmentContract`: Section 4 smart-contract investment
  verification system (`main.tex:281-351`).

## Main results

* `Papers.arxiv_2506_17504.executeInvestmentContract_transferred_iff`: exact dual-verification
  execution criterion (`main.tex:335-342`).
* `Papers.arxiv_2506_17504.honest_system_execution_succeeds`: completeness and balance
  conservation of honest 6-step system execution (`main.tex:296-344`).
* `Papers.arxiv_2506_17504.system_onchain_privacy_eq_invisibility`,
  `Papers.arxiv_2506_17504.system_investor_forge_le_unforgeability`,
  `Papers.arxiv_2506_17504.system_operator_forge_le_maliciousSigner`, and
  `Papers.arxiv_2506_17504.system_advertisement_zero_knowledge`: Section 4.2 security
  reductions (`main.tex:346-351`).
-/

public section

namespace Papers.arxiv_2506_17504

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped NNReal

/-! ### Section 2: ECDSA in Ethereum (`main.tex:197-206`) -/

/-- ECDSA signature scheme syntax `(ECDSA.KeyGen, ECDSA.Sign, ECDSA.Verify)` (`main.tex:205`),
directly instantiating `Cslib.Crypto.Signature.Scheme`. -/
abbrev EcdsaScheme (VK SK Tx Sig : Type) :=
  Cslib.Crypto.Signature.Scheme VK SK Tx Sig

/-- Recoverable ECDSA signature scheme (`main.tex:200-201`): verification recovers a verification
key from the transaction and signature and checks whether its address matches the sender's
wallet address. -/
structure RecoverableSignatureScheme (VK SK Tx Sig Addr : Type) [DecidableEq Addr]
    extends EcdsaScheme VK SK Tx Sig where
  /-- Maps a verification key to a wallet address (e.g., hash of the public key). -/
  address : VK → Addr
  /-- Recovers a candidate verification key from a transaction and signature. -/
  recover : Tx → Sig → Option VK
  /-- Verification accepts iff the recovered verification key has the sender's address. -/
  verify_eq_recover : ∀ vk tx sig,
    verify vk tx sig = match recover tx sig with
      | some vk' => decide (address vk' = address vk)
      | none => false

/-- In a recoverable signature scheme, key recovery succeeding with the signer's key implies
signature verification accepts. -/
theorem RecoverableSignatureScheme.verify_of_recover_eq
    {VK SK Tx Sig Addr : Type} [DecidableEq Addr]
    (E : RecoverableSignatureScheme VK SK Tx Sig Addr)
    {vk : VK} {tx : Tx} {sig : Sig} (hrec : E.recover tx sig = some vk) :
    E.verify vk tx sig = true := by
  rw [E.verify_eq_recover, hrec]
  simp

/-! ### Section 3.1: Syntax of Nominative Signatures (Definition 1, `main.tex:212-237`) -/

/-- Convertible nominative signature scheme syntax (Definition 1, `main.tex:212-237`, following
Hanaoka–Schuldt 2016): setup, signer/nominee key generation, signing message generation,
nominee signature completion, token conversion, public token verification, and the confirmation
and disavowal relations. -/
structure NominativeSignatureScheme
    (Par PKS SKS PKN SKN Msg Delta Sig Token : Type) where
  /-- Public parameter generation `Setup(1^λ)`. -/
  setup : ProbComp Par
  /-- Signer key generation `KeyGen_S(par)`. -/
  keyGenS : Par → ProbComp (PKS × SKS)
  /-- Nominee key generation `KeyGen_N(par)`. -/
  keyGenN : Par → ProbComp (PKN × SKN)
  /-- Signer's signing message algorithm `Sign(par, pk_N, m, sk_S)`. -/
  sign : Par → PKN → Msg → SKS → ProbComp Delta
  /-- Nominee's signature generation `Receive(par, pk_S, m, δ, sk_N)`, returning `none` (`⊥`) on
  invalid `δ`. -/
  receive : Par → PKS → Msg → Delta → SKN → ProbComp (Option Sig)
  /-- Nominee's token conversion `Convert(par, pk_S, m, σ, sk_N)`, returning `none` (`⊥`) on
  invalid `σ`. -/
  convert : Par → PKS → Msg → Sig → SKN → ProbComp (Option Token)
  /-- Public token verification `TkVerify(par, pk_S, pk_N, m, σ, tk)`. -/
  tkVerify : Par → PKS → PKN → Msg → Sig → Token → Bool
  /-- Confirmation relation proved interactively by `(Confirm(sk_N), V_C)`. -/
  confirmRel : Par → PKS → PKN → Msg → Sig → SKN → Prop
  /-- Disavowal relation proved interactively by `(Disavow(sk_N), V_D)`. -/
  disavowRel : Par → PKS → PKN → Msg → Sig → SKN → Prop

namespace NominativeSignatureScheme

variable {Par PKS SKS PKN SKN Msg Delta Sig Token : Type}

/-- Correctness of a convertible nominative signature scheme (`main.tex:247-252`): honest
`Sign` → `Receive` → `Convert` succeeds without returning `⊥`, `TkVerify` accepts the resulting
token, `confirmRel` holds for honestly generated signatures, and `confirmRel` / `disavowRel`
are mutually exclusive on supported keys. -/
structure Correct (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token) :
    Prop where
  /-- Honest `Receive` never outputs `⊥` on an honest signing message `δ`. -/
  receive_some : ∀ par ∈ (ProbComp.eval NS.setup).support,
    ∀ keysS ∈ (ProbComp.eval (NS.keyGenS par)).support,
    ∀ keysN ∈ (ProbComp.eval (NS.keyGenN par)).support,
    ∀ m, ∀ δ ∈ (ProbComp.eval (NS.sign par keysN.1 m keysS.2)).support,
    ∀ res ∈ (ProbComp.eval (NS.receive par keysS.1 m δ keysN.2)).support,
      res.isSome = true
  /-- Honest `Convert` never outputs `⊥` on an honestly received signature `σ`. -/
  convert_some : ∀ par ∈ (ProbComp.eval NS.setup).support,
    ∀ keysS ∈ (ProbComp.eval (NS.keyGenS par)).support,
    ∀ keysN ∈ (ProbComp.eval (NS.keyGenN par)).support,
    ∀ m, ∀ δ ∈ (ProbComp.eval (NS.sign par keysN.1 m keysS.2)).support,
    ∀ σ, some σ ∈ (ProbComp.eval (NS.receive par keysS.1 m δ keysN.2)).support →
    ∀ res ∈ (ProbComp.eval (NS.convert par keysS.1 m σ keysN.2)).support,
      res.isSome = true
  /-- `TkVerify` accepts every token converted from an honestly generated signature. -/
  tkVerify_true : ∀ par ∈ (ProbComp.eval NS.setup).support,
    ∀ keysS ∈ (ProbComp.eval (NS.keyGenS par)).support,
    ∀ keysN ∈ (ProbComp.eval (NS.keyGenN par)).support,
    ∀ m, ∀ δ ∈ (ProbComp.eval (NS.sign par keysN.1 m keysS.2)).support,
    ∀ σ, some σ ∈ (ProbComp.eval (NS.receive par keysS.1 m δ keysN.2)).support →
    ∀ tk, some tk ∈ (ProbComp.eval (NS.convert par keysS.1 m σ keysN.2)).support →
      NS.tkVerify par keysS.1 keysN.1 m σ tk = true
  /-- An honestly generated signature satisfies the confirmation relation with witness `sk_N`. -/
  confirm_holds : ∀ par ∈ (ProbComp.eval NS.setup).support,
    ∀ keysS ∈ (ProbComp.eval (NS.keyGenS par)).support,
    ∀ keysN ∈ (ProbComp.eval (NS.keyGenN par)).support,
    ∀ m, ∀ δ ∈ (ProbComp.eval (NS.sign par keysN.1 m keysS.2)).support,
    ∀ σ, some σ ∈ (ProbComp.eval (NS.receive par keysS.1 m δ keysN.2)).support →
      NS.confirmRel par keysS.1 keysN.1 m σ keysN.2
  /-- On supported parameters and keys, `confirmRel` and `disavowRel` never hold
  simultaneously. -/
  confirm_disavow_disjoint : ∀ par ∈ (ProbComp.eval NS.setup).support,
    ∀ keysS ∈ (ProbComp.eval (NS.keyGenS par)).support,
    ∀ keysN ∈ (ProbComp.eval (NS.keyGenN par)).support,
    ∀ m σ, ¬ (NS.confirmRel par keysS.1 keysN.1 m σ keysN.2 ∧
              NS.disavowRel par keysS.1 keysN.1 m σ keysN.2)

/-- Honest signature generation transcript `(par, pk_S, sk_S, pk_N, sk_N, σ)` for a message `m`,
defaulting to `fallbackSig` if `receive` returns `none`. -/
@[expose] def honestSigView (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (fallbackSig : Par → Sig) (m : Msg) : ProbComp (Par × PKS × SKS × PKN × Sig) := do
  let par ← NS.setup
  let (pkS, skS) ← NS.keyGenS par
  let (pkN, skN) ← NS.keyGenN par
  let δ ← NS.sign par pkN m skS
  let sigOpt ← NS.receive par pkS m δ skN
  return (par, pkS, skS, pkN, sigOpt.getD (fallbackSig par))

/-- Random signature view `(par, pk_S, sk_S, pk_N, σ_rand)` where `σ_rand` is drawn independently
from `randSig par`. -/
@[expose] def randomSigView (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (randSig : Par → ProbComp Sig) : ProbComp (Par × PKS × SKS × PKN × Sig) := do
  let par ← NS.setup
  let (pkS, skS) ← NS.keyGenS par
  let (pkN, _) ← NS.keyGenN par
  let σ ← randSig par
  return (par, pkS, skS, pkN, σ)

/-! ### Section 3.2: Security of Nominative Signatures (`main.tex:254-270`) -/

/-- Real-world invisibility experiment (`main.tex:259`): a distinguisher holding the signer's
secret key `sk_S` observes an honestly generated nominative signature on `m`. -/
@[expose] def invisibilityRealExperiment
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (fallbackSig : Par → Sig) (m : Msg)
    (D : Par × PKS × SKS × PKN × Sig → Experiment) : Experiment :=
  NS.honestSigView fallbackSig m >>= D

/-- Random-world invisibility experiment (`main.tex:259`): the same distinguisher observes a
randomly sampled element of the signature space instead of a real nominative signature. -/
@[expose] def invisibilityRandomExperiment
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (randSig : Par → ProbComp Sig)
    (D : Par × PKS × SKS × PKN × Sig → Experiment) : Experiment :=
  NS.randomSigView randSig >>= D

/-- Invisibility advantage (`main.tex:259`): distinguishing advantage between an honestly generated
nominative signature and a random value, even given `sk_S`. -/
noncomputable def invisibilityAdvantage
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (fallbackSig : Par → Sig) (randSig : Par → ProbComp Sig) (m : Msg)
    (D : Par × PKS × SKS × PKN × Sig → Experiment) : ℝ≥0 :=
  Experiment.advantage
    (NS.invisibilityRealExperiment fallbackSig m D)
    (NS.invisibilityRandomExperiment randSig D)

/-- Unfolding the invisibility advantage into `Experiment.advantage` between the real and random
invisibility experiments. -/
theorem invisibilityAdvantage_eq
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (fallbackSig : Par → Sig) (randSig : Par → ProbComp Sig) (m : Msg)
    (D : Par × PKS × SKS × PKN × Sig → Experiment) :
    NS.invisibilityAdvantage fallbackSig randSig m D =
      Experiment.advantage
        (NS.invisibilityRealExperiment fallbackSig m D)
        (NS.invisibilityRandomExperiment randSig D) := by
  rfl

/-- Evaluation distribution of the real-world invisibility experiment (`main.tex:259`). -/
theorem eval_invisibilityRealExperiment
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (fallbackSig : Par → Sig) (m : Msg)
    (D : Par × PKS × SKS × PKN × Sig → Experiment) :
    ProbComp.eval (NS.invisibilityRealExperiment fallbackSig m D) =
      (ProbComp.eval NS.setup).bind fun par =>
      (ProbComp.eval (NS.keyGenS par)).bind fun keysS =>
      (ProbComp.eval (NS.keyGenN par)).bind fun keysN =>
      (ProbComp.eval (NS.sign par keysN.1 m keysS.2)).bind fun δ =>
      (ProbComp.eval (NS.receive par keysS.1 m δ keysN.2)).bind fun σOpt =>
      ProbComp.eval (D (par, keysS.1, keysS.2, keysN.1, σOpt.getD (fallbackSig par))) := by
  simp only [invisibilityRealExperiment, honestSigView, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- Evaluation distribution of the random-world invisibility experiment (`main.tex:259`). -/
theorem eval_invisibilityRandomExperiment
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (randSig : Par → ProbComp Sig)
    (D : Par × PKS × SKS × PKN × Sig → Experiment) :
    ProbComp.eval (NS.invisibilityRandomExperiment randSig D) =
      (ProbComp.eval NS.setup).bind fun par =>
      (ProbComp.eval (NS.keyGenS par)).bind fun keysS =>
      (ProbComp.eval (NS.keyGenN par)).bind fun keysN =>
      (ProbComp.eval (randSig par)).bind fun σ =>
      ProbComp.eval (D (par, keysS.1, keysS.2, keysN.1, σ)) := by
  simp only [invisibilityRandomExperiment, randomSigView, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- Unforgeability experiment against a malicious nominee (`main.tex:262`): the adversary receives
`(par, pk_S, pk_N, sk_N)`, has oracle access to `Sign(par, pk_N, ·, sk_S)`, and wins by producing
a valid `(m*, σ*, tk*)` whose message `m*` was never queried to the signer. -/
@[expose] def unforgeabilityExperiment [DecidableEq Msg]
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (A : Par → PKS → PKN → SKN →
      ProbOracleComp (fun _ : Msg => Delta) (Msg × Sig × Token)) : Experiment := do
  let par ← NS.setup
  let (pkS, skS) ← NS.keyGenS par
  let (pkN, skN) ← NS.keyGenN par
  let ((m, σ, tk), log) ← (A par pkS pkN skN).runLog (fun q => NS.sign par pkN q skS)
  return NS.tkVerify par pkS pkN m σ tk && decide (m ∉ log.map Prod.fst)

/-- Security against malicious signers experiment (`main.tex:265`): the adversary receives
`(par, pk_S, sk_S, pk_N)`, has oracle access to `Receive(par, pk_S, ·, ·, sk_N)`, and wins by
producing a valid `(m*, σ*, tk*)` for a message `m*` never queried to the nominee. -/
@[expose] def maliciousSignerExperiment [DecidableEq Msg]
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (A : Par → PKS → SKS → PKN →
      ProbOracleComp (fun _ : Msg × Delta => Option Sig) (Msg × Sig × Token)) : Experiment := do
  let par ← NS.setup
  let (pkS, skS) ← NS.keyGenS par
  let (pkN, skN) ← NS.keyGenN par
  let ((m, σ, tk), log) ←
    (A par pkS skS pkN).runLog (fun q => NS.receive par pkS q.1 q.2 skN)
  return NS.tkVerify par pkS pkN m σ tk && decide (m ∉ log.map (fun p => p.1.1))

end NominativeSignatureScheme

/-- A nominative signature scheme equipped with interactive Sigma protocols for confirmation
`(Confirm, V_C)` and disavowal `(Disavow, V_D)` (`main.tex:230-235, 269`). -/
structure InteractiveNominativeScheme
    (Par PKS SKS PKN SKN Msg Delta Sig Token CommC ChalC RespC CommD ChalD RespD : Type)
    extends NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token where
  /-- Interactive confirmation protocol `(Confirm(sk_N), V_C)`. -/
  confirmProtocol :
    SigmaProtocol SKN (Par × PKS × PKN × Msg × Sig) CommC ChalC RespC
  /-- Interactive disavowal protocol `(Disavow(sk_N), V_D)`. -/
  disavowProtocol :
    SigmaProtocol SKN (Par × PKS × PKN × Msg × Sig) CommD ChalD RespD

/-- Protocol non-transferability (`main.tex:269`): the interactive confirmation protocol admits a
zero-knowledge simulator `sim` reproducing honest transcripts from public inputs alone without
`sk_N` (`Cslib.Crypto.Protocols.SigmaProtocol.SpecialHVZK`). -/
def InteractiveNominativeScheme.ProtocolNonTransferable
    {Par PKS SKS PKN SKN Msg Delta Sig Token CommC ChalC RespC CommD ChalD RespD : Type}
    (INS : InteractiveNominativeScheme Par PKS SKS PKN SKN Msg Delta Sig Token
      CommC ChalC RespC CommD ChalD RespD)
    (sim : (Par × PKS × PKN × Msg × Sig) → ChalC → PMF (CommC × RespC)) : Prop :=
  INS.confirmProtocol.SpecialHVZK
    (fun skN stmt => INS.confirmRel stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2.1 stmt.2.2.2.2 skN)
    sim

/-! ### Section 4: Proposed Smart Contract Verification System (`main.tex:281-351`) -/

/-- Configuration of the investment management smart contract (`main.tex:298-344`). -/
@[ext] structure ContractConfig (Msg : Type) where
  /-- Minimum advance payment required from the investor in Step 1.1 (`main.tex:305`). -/
  requiredDeposit : ℕ
  /-- Investment amount transferred upon trigger execution in Step 6.2 (`main.tex:340`). -/
  transferAmount : ℕ
  /-- Program source code `m` of the deployed smart contract (`main.tex:298`). -/
  contractCode : Msg

/-- On-chain state of the investment management smart contract (`main.tex:296-344`). -/
@[ext] structure ContractState (Sig : Type) where
  /-- Advance payment amount transferred by the investor in Step 1.1. -/
  depositPaid : ℕ
  /-- Whether the business operator verified the advance payment (`main.tex:305`). -/
  depositAccepted : Bool
  /-- Nominative signature `σ` stored on the smart contract in Step 3 (`main.tex:320`). -/
  storedSig : Option Sig
  /-- Remaining wallet balance of the investor. -/
  investorBalance : ℕ
  /-- Wallet balance of the business operator. -/
  operatorBalance : ℕ
  /-- Whether the investment transfer in Step 6.2 has executed. -/
  transferred : Bool

/-- Step 1.1 (`main.tex:305`): investor makes an advance payment `deposit` to the business
operator's wallet; the business operator rejects further processing if `deposit` is below
`cfg.requiredDeposit` (or exceeds the investor's wallet balance). -/
@[expose] def advancePaymentStep {Msg Sig : Type} (cfg : ContractConfig Msg)
    (initInvestorBal initOperatorBal deposit : ℕ) : ContractState Sig :=
  if cfg.requiredDeposit ≤ deposit ∧ deposit ≤ initInvestorBal then
    { depositPaid := deposit
      depositAccepted := true
      storedSig := none
      investorBalance := initInvestorBal - deposit
      operatorBalance := initOperatorBal + deposit
      transferred := false }
  else
    { depositPaid := 0
      depositAccepted := false
      storedSig := none
      investorBalance := initInvestorBal
      operatorBalance := initOperatorBal
      transferred := false }

/-- Step 3 (`main.tex:320`): store the nominative signature `σ` on the management smart contract
if the advance payment has been accepted and no transfer has yet occurred. -/
@[expose] def storeNominativeSig {Sig : Type} (st : ContractState Sig) (σ : Sig) :
    ContractState Sig :=
  if st.depositAccepted && !st.transferred then
    { st with storedSig := some σ }
  else
    st

/-- Step 6 (`main.tex:332-342`): trigger verification (`TkVerify` and `ECDSA.Verify`) and
conditional fund transfer execution in the management smart contract. -/
@[expose] def executeInvestmentContract
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (cfg : ContractConfig Msg) (par : Par) (pkS : PKS) (pkN : PKN) (vk : VK)
    (st : ContractState Sig) (tk : Token) (tx : Tx) (eSig : ESig) :
    ContractState Sig :=
  match st.storedSig with
  | none => st
  | some σ =>
    if st.depositAccepted && !st.transferred &&
        decide (cfg.transferAmount ≤ st.investorBalance) &&
        NS.tkVerify par pkS pkN cfg.contractCode σ tk &&
        ecdsa.verify vk tx eSig then
      { st with
        investorBalance := st.investorBalance - cfg.transferAmount
        operatorBalance := st.operatorBalance + cfg.transferAmount
        transferred := true }
    else
      st

/-- Step 1.1 halts (`depositAccepted = false`) whenever the advance payment is insufficient
(`main.tex:305`). -/
theorem advancePaymentStep_halts_of_lt {Msg Sig : Type} (cfg : ContractConfig Msg)
    (initInvestorBal initOperatorBal deposit : ℕ) (hlt : deposit < cfg.requiredDeposit) :
    (advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit).depositAccepted =
      false := by
  have hnot : ¬ (cfg.requiredDeposit ≤ deposit ∧ deposit ≤ initInvestorBal) :=
    fun h => Nat.not_le_of_gt hlt h.1
  simp [advancePaymentStep, hnot]

/-- Step 1.1 conserves total funds across the investor and business operator wallets. -/
theorem advancePaymentStep_conserves_balance {Msg Sig : Type} (cfg : ContractConfig Msg)
    (initInvestorBal initOperatorBal deposit : ℕ) :
    let st := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
    st.investorBalance + st.operatorBalance = initInvestorBal + initOperatorBal := by
  dsimp only [advancePaymentStep]
  split_ifs with h
  · dsimp only
    omega
  · rfl

/-- Step 6 conserves total funds across the investor and business operator wallets. -/
theorem executeInvestmentContract_conserves_balance
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (cfg : ContractConfig Msg) (par : Par) (pkS : PKS) (pkN : PKN) (vk : VK)
    (st : ContractState Sig) (tk : Token) (tx : Tx) (eSig : ESig) :
    let st' := executeInvestmentContract NS ecdsa cfg par pkS pkN vk st tk tx eSig
    st'.investorBalance + st'.operatorBalance = st.investorBalance + st.operatorBalance := by
  dsimp only [executeInvestmentContract]
  cases hsig : st.storedSig with
  | none => rfl
  | some σ =>
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hbal : cfg.transferAmount ≤ st.investorBalance := h.1.1.2
      dsimp only
      omega
    · rfl

/-- Exact execution criterion for Step 6 (`main.tex:335-342`): when the contract has not yet
executed (`st.transferred = false`), `executeInvestmentContract` transfers funds iff the advance
payment was accepted, a signature `σ` is stored on-chain, the investor has sufficient balance,
`TkVerify` accepts `tk`, and `ECDSA.Verify` accepts `eSig`. -/
theorem executeInvestmentContract_transferred_iff
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (cfg : ContractConfig Msg) (par : Par) (pkS : PKS) (pkN : PKN) (vk : VK)
    (st : ContractState Sig) (hnot : st.transferred = false)
    (tk : Token) (tx : Tx) (eSig : ESig) :
    (executeInvestmentContract NS ecdsa cfg par pkS pkN vk st tk tx eSig).transferred = true ↔
      st.depositAccepted = true ∧
      cfg.transferAmount ≤ st.investorBalance ∧
      ∃ σ, st.storedSig = some σ ∧
        NS.tkVerify par pkS pkN cfg.contractCode σ tk = true ∧
        ecdsa.verify vk tx eSig = true := by
  dsimp only [executeInvestmentContract]
  cases hsig : st.storedSig with
  | none =>
    simp [hnot]
  | some σ =>
    dsimp only
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      refine ⟨fun _ => ⟨h.1.1.1.1, h.1.1.2, σ, rfl, h.1.2, h.2⟩, fun _ => rfl⟩
    · simp only [hnot, Bool.false_eq_true, false_iff, not_and, not_exists]
      intro hdep hbal σ' hσ' htk hecdsa
      cases hσ'
      apply h
      simp [hdep, hnot, hbal, htk, hecdsa]

/-- Step 6.2 safety (`main.tex:341`): if the verification token `tk` is rejected by `TkVerify`,
the smart contract leaves state and balances unchanged. -/
theorem executeInvestmentContract_no_transfer_of_invalid_tk
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (cfg : ContractConfig Msg) (par : Par) (pkS : PKS) (pkN : PKN) (vk : VK)
    (st : ContractState Sig) (tk : Token) (tx : Tx) (eSig : ESig)
    (hbad : ∀ σ, st.storedSig = some σ →
      NS.tkVerify par pkS pkN cfg.contractCode σ tk = false) :
    executeInvestmentContract NS ecdsa cfg par pkS pkN vk st tk tx eSig = st := by
  dsimp only [executeInvestmentContract]
  cases hsig : st.storedSig with
  | none => rfl
  | some σ =>
    simp [hbad σ hsig]

/-- Step 6.2 safety (`main.tex:341`): if the ECDSA signature `eSig` is rejected by `ECDSA.Verify`,
the smart contract leaves state and balances unchanged. -/
theorem executeInvestmentContract_no_transfer_of_invalid_ecdsa
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (cfg : ContractConfig Msg) (par : Par) (pkS : PKS) (pkN : PKN) (vk : VK)
    (st : ContractState Sig) (tk : Token) (tx : Tx) (eSig : ESig)
    (hbad : ecdsa.verify vk tx eSig = false) :
    executeInvestmentContract NS ecdsa cfg par pkS pkN vk st tk tx eSig = st := by
  dsimp only [executeInvestmentContract]
  cases st.storedSig <;> simp [hbad]

/-- Step 1.1 safety (`main.tex:305`): if the advance payment was not accepted, storing a signature
and invoking the smart contract cannot trigger any transfer. -/
theorem executeInvestmentContract_no_transfer_of_deposit_rejected
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (cfg : ContractConfig Msg) (par : Par) (pkS : PKS) (pkN : PKN) (vk : VK)
    (st : ContractState Sig) (hrej : st.depositAccepted = false)
    (tk : Token) (tx : Tx) (eSig : ESig) :
    executeInvestmentContract NS ecdsa cfg par pkS pkN vk st tk tx eSig = st := by
  dsimp only [executeInvestmentContract]
  cases st.storedSig <;> simp [hrej]

/-- Completeness of the proposed 6-step system (`main.tex:296-344`): given a correct nominative
signature scheme, a correct ECDSA scheme, sufficient advance payment, and sufficient remaining
balance, every honest run of Steps 1–6 satisfies the Step 4 confirmation relation, transfers
`cfg.transferAmount` from investor to operator, and conserves total funds. -/
theorem honest_system_execution_succeeds
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (hNS : NS.Correct)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (hEcdsa : ecdsa.Correct)
    (cfg : ContractConfig Msg)
    (initInvestorBal initOperatorBal deposit : ℕ)
    (hdep : cfg.requiredDeposit ≤ deposit)
    (hbal : deposit + cfg.transferAmount ≤ initInvestorBal)
    {par : Par} (hpar : par ∈ (ProbComp.eval NS.setup).support)
    {keysS : PKS × SKS} (hS : keysS ∈ (ProbComp.eval (NS.keyGenS par)).support)
    {keysN : PKN × SKN} (hN : keysN ∈ (ProbComp.eval (NS.keyGenN par)).support)
    {ecdsaKeys : VK × SK} (hE : ecdsaKeys ∈ (ProbComp.eval ecdsa.keyGen).support)
    {δ : Delta} (hδ : δ ∈ (ProbComp.eval (NS.sign par keysN.1 cfg.contractCode keysS.2)).support)
    {σ : Sig}
    (hσ : some σ ∈ (ProbComp.eval (NS.receive par keysS.1 cfg.contractCode δ keysN.2)).support)
    {tk : Token}
    (htk : some tk ∈ (ProbComp.eval (NS.convert par keysS.1 cfg.contractCode σ keysN.2)).support)
    (tx : Tx)
    {eSig : ESig} (heSig : eSig ∈ (ProbComp.eval (ecdsa.sign ecdsaKeys.2 tx)).support) :
    let st₁ := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
    let st₃ := storeNominativeSig st₁ σ
    let st₆ := executeInvestmentContract NS ecdsa cfg par keysS.1 keysN.1 ecdsaKeys.1
      st₃ tk tx eSig
    NS.confirmRel par keysS.1 keysN.1 cfg.contractCode σ keysN.2 ∧
    st₆.transferred = true ∧
    st₆.investorBalance = initInvestorBal - deposit - cfg.transferAmount ∧
    st₆.operatorBalance = initOperatorBal + deposit + cfg.transferAmount := by
  have hdep_bal : deposit ≤ initInvestorBal := le_trans (Nat.le_add_right _ _) hbal
  have hrem : cfg.transferAmount ≤ initInvestorBal - deposit := by omega
  have htkv : NS.tkVerify par keysS.1 keysN.1 cfg.contractCode σ tk = true :=
    hNS.tkVerify_true par hpar keysS hS keysN hN cfg.contractCode δ hδ σ hσ tk htk
  have hev : ecdsa.verify ecdsaKeys.1 tx eSig = true :=
    hEcdsa ecdsaKeys hE tx eSig heSig
  have hconf : NS.confirmRel par keysS.1 keysN.1 cfg.contractCode σ keysN.2 :=
    hNS.confirm_holds par hpar keysS hS keysN hN cfg.contractCode δ hδ σ hσ
  refine ⟨hconf, ?_, ?_, ?_⟩ <;>
    simp [advancePaymentStep, storeNominativeSig, executeInvestmentContract,
      hdep, hdep_bal, hrem, htkv, hev]

/-! ### Section 4.2: Security Properties of the Proposed System (`main.tex:346-351`) -/

/-- On-chain privacy (`main.tex:350`): publishing the nominative signature `σ` inside the public
smart contract state `storeNominativeSig st₁ σ` gives any adversary no greater distinguishing
advantage than the invisibility advantage of the underlying nominative signature scheme. -/
theorem system_onchain_privacy_eq_invisibility
    {Par PKS SKS PKN SKN Msg Delta Sig Token : Type}
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (fallbackSig : Par → Sig) (randSig : Par → ProbComp Sig)
    (cfg : ContractConfig Msg) (initInvestorBal initOperatorBal deposit : ℕ)
    (D : Par × PKS × SKS × PKN × ContractState Sig → Experiment) :
    let st₁ := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
    let liftD : Par × PKS × SKS × PKN × Sig → Experiment :=
      fun ⟨par, pkS, skS, pkN, σ⟩ => D (par, pkS, skS, pkN, storeNominativeSig st₁ σ)
    Experiment.advantage
      (NS.honestSigView fallbackSig cfg.contractCode >>= liftD)
      (NS.randomSigView randSig >>= liftD) =
      NS.invisibilityAdvantage fallbackSig randSig cfg.contractCode liftD := by
  rfl

private theorem eval_runLog_sample_bind {Q R α β γ : Type}
    (p : ProbComp α) (k : α → ProbOracleComp (fun _ : Q => R) β) (f : β → γ)
    (O : Q → ProbComp R) :
    ProbComp.eval (((do
        let a ← ProbOracleComp.sample p
        let b ← k a
        return f b)).runLog O) =
      (ProbComp.eval p).bind fun a =>
        (ProbComp.eval ((k a).runLog O)).map fun x => (f x.1, x.2) := by
  simp only [ProbOracleComp.runLog, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure]
  have hlift : ProbComp.eval ((StateT.lift (m := ProbComp) (σ := List (Q × R)) p).run []) =
      (ProbComp.eval p).bind fun a => PMF.pure (a, ([] : List (Q × R))) := by
    change ProbComp.eval (p >>= fun a => pure (a, [])) = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [hlift, PMF.bind_bind]
  congr 1; funext a
  rw [PMF.pure_bind]
  rfl

/-- Investor unforgeability in the proposed system (`main.tex:348`): a malicious investor who
holds `(sk_N, sk_ECDSA)` and triggers contract execution on an unagreed contract code `m*`
directly wins the underlying nominative signature unforgeability experiment with at least the
same probability. -/
theorem system_investor_forge_le_unforgeability
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type} [DecidableEq Msg]
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (requiredDeposit transferAmount initInvestorBal initOperatorBal deposit : ℕ)
    (A : Par → PKS → PKN → SKN → VK → SK →
      ProbOracleComp (fun _ : Msg => Delta) (Msg × Sig × Token × Tx × ESig)) :
    let systemGame : Experiment := do
      let par ← NS.setup
      let (pkS, skS) ← NS.keyGenS par
      let (pkN, skN) ← NS.keyGenN par
      let (vk, sk) ← ecdsa.keyGen
      let ((m, σ, tk, tx, eSig), log) ←
        (A par pkS pkN skN vk sk).runLog (fun q => NS.sign par pkN q skS)
      let cfg : ContractConfig Msg := ⟨requiredDeposit, transferAmount, m⟩
      let st₁ := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
      let st₃ := storeNominativeSig st₁ σ
      let st₆ := executeInvestmentContract NS ecdsa cfg par pkS pkN vk st₃ tk tx eSig
      return st₆.transferred && decide (m ∉ log.map Prod.fst)
    let forger : Par → PKS → PKN → SKN →
        ProbOracleComp (fun _ : Msg => Delta) (Msg × Sig × Token) :=
      fun par pkS pkN skN => do
        let keys ← ProbOracleComp.sample ecdsa.keyGen
        let res ← A par pkS pkN skN keys.1 keys.2
        return (res.1, res.2.1, res.2.2.1)
    systemGame.succProbability ≤ (NS.unforgeabilityExperiment forger).succProbability := by
  intro systemGame forger
  apply Game.succProbability_mono
  simp only [systemGame, NominativeSignatureScheme.unforgeabilityExperiment, forger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun par _ =>
    PMF.bind_apply_mono_on_support _ _ fun ⟨pkS, skS⟩ _ =>
      PMF.bind_apply_mono_on_support _ _ fun ⟨pkN, skN⟩ _ => ?_
  rw [eval_runLog_sample_bind ecdsa.keyGen (fun k => A par pkS pkN skN k.1 k.2)
    (fun r => (r.1, r.2.1, r.2.2.1)), PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨vk, sk⟩ _ => ?_
  rw [PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨m, σ, tk, tx, eSig⟩, log⟩ _ => ?_
  set cfg : ContractConfig Msg := ⟨requiredDeposit, transferAmount, m⟩
  set st₁ := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
  set st₃ := storeNominativeSig st₁ σ
  set st₆ := executeInvestmentContract NS ecdsa cfg par pkS pkN vk st₃ tk tx eSig
  by_cases hwin : (st₆.transferred && decide (m ∉ log.map Prod.fst)) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    have hnot₁ : st₁.transferred = false := by
      dsimp only [st₁, advancePaymentStep]; split_ifs <;> rfl
    have hnot₃ : st₃.transferred = false := by
      dsimp only [st₃, storeNominativeSig]; split_ifs <;> simp [hnot₁]
    have hexec := (executeInvestmentContract_transferred_iff NS ecdsa cfg par pkS pkN vk st₃
      hnot₃ tk tx eSig).mp hwin.1
    obtain ⟨hdep, _, σ', hσ', htkv, _⟩ := hexec
    have hdep₁ : st₁.depositAccepted = true := by
      dsimp only [st₃, storeNominativeSig] at hdep
      split_ifs at hdep <;> exact hdep
    have hσeq : σ' = σ := by
      dsimp only [st₃, storeNominativeSig] at hσ'
      simp only [hdep₁, hnot₁, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hσ'
      exact hσ'.symm
    subst hσeq
    dsimp only [cfg] at htkv
    simp [hwin.1, hwin.2, htkv]
  · have hfalse : (st₆.transferred && decide (m ∉ log.map Prod.fst)) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-- Business operator unforgeability in the proposed system (`main.tex:348`): a malicious
business operator holding `sk_S` who triggers contract execution on a contract code `m*` without
investor participation directly wins the `maliciousSignerExperiment` with at least the same
probability. -/
theorem system_operator_forge_le_maliciousSigner
    {Par PKS SKS PKN SKN Msg Delta Sig Token VK SK Tx ESig : Type} [DecidableEq Msg]
    (NS : NominativeSignatureScheme Par PKS SKS PKN SKN Msg Delta Sig Token)
    (ecdsa : EcdsaScheme VK SK Tx ESig)
    (requiredDeposit transferAmount initInvestorBal initOperatorBal deposit : ℕ)
    (A : Par → PKS → SKS → PKN → VK →
      ProbOracleComp (fun _ : Msg × Delta => Option Sig) (Msg × Sig × Token × Tx × ESig)) :
    let systemGame : Experiment := do
      let par ← NS.setup
      let (pkS, skS) ← NS.keyGenS par
      let (pkN, skN) ← NS.keyGenN par
      let (vk, _) ← ecdsa.keyGen
      let ((m, σ, tk, tx, eSig), log) ←
        (A par pkS skS pkN vk).runLog (fun q => NS.receive par pkS q.1 q.2 skN)
      let cfg : ContractConfig Msg := ⟨requiredDeposit, transferAmount, m⟩
      let st₁ := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
      let st₃ := storeNominativeSig st₁ σ
      let st₆ := executeInvestmentContract NS ecdsa cfg par pkS pkN vk st₃ tk tx eSig
      return st₆.transferred && decide (m ∉ log.map (fun p => p.1.1))
    let forger : Par → PKS → SKS → PKN →
        ProbOracleComp (fun _ : Msg × Delta => Option Sig) (Msg × Sig × Token) :=
      fun par pkS skS pkN => do
        let keys ← ProbOracleComp.sample ecdsa.keyGen
        let res ← A par pkS skS pkN keys.1
        return (res.1, res.2.1, res.2.2.1)
    systemGame.succProbability ≤ (NS.maliciousSignerExperiment forger).succProbability := by
  intro systemGame forger
  apply Game.succProbability_mono
  simp only [systemGame, NominativeSignatureScheme.maliciousSignerExperiment, forger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun par _ =>
    PMF.bind_apply_mono_on_support _ _ fun ⟨pkS, skS⟩ _ =>
      PMF.bind_apply_mono_on_support _ _ fun ⟨pkN, skN⟩ _ => ?_
  rw [eval_runLog_sample_bind ecdsa.keyGen (fun k => A par pkS skS pkN k.1)
    (fun r => (r.1, r.2.1, r.2.2.1)), PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨vk, _⟩ _ => ?_
  rw [PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun ⟨⟨m, σ, tk, tx, eSig⟩, log⟩ _ => ?_
  set cfg : ContractConfig Msg := ⟨requiredDeposit, transferAmount, m⟩
  set st₁ := advancePaymentStep (Sig := Sig) cfg initInvestorBal initOperatorBal deposit
  set st₃ := storeNominativeSig st₁ σ
  set st₆ := executeInvestmentContract NS ecdsa cfg par pkS pkN vk st₃ tk tx eSig
  by_cases hwin : (st₆.transferred && decide (m ∉ log.map (fun p => p.1.1))) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
    have hnot₁ : st₁.transferred = false := by
      dsimp only [st₁, advancePaymentStep]; split_ifs <;> rfl
    have hnot₃ : st₃.transferred = false := by
      dsimp only [st₃, storeNominativeSig]; split_ifs <;> simp [hnot₁]
    have hexec := (executeInvestmentContract_transferred_iff NS ecdsa cfg par pkS pkN vk st₃
      hnot₃ tk tx eSig).mp hwin.1
    obtain ⟨hdep, _, σ', hσ', htkv, _⟩ := hexec
    have hdep₁ : st₁.depositAccepted = true := by
      dsimp only [st₃, storeNominativeSig] at hdep
      split_ifs at hdep <;> exact hdep
    have hσeq : σ' = σ := by
      dsimp only [st₃, storeNominativeSig] at hσ'
      simp only [hdep₁, hnot₁, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hσ'
      exact hσ'.symm
    subst hσeq
    dsimp only [cfg] at htkv
    simp [hwin.1, hwin.2, htkv]
  · have hfalse : (st₆.transferred && decide (m ∉ log.map (fun p => p.1.1))) = false :=
      Bool.eq_false_iff.mpr hwin
    rw [hfalse]
    simp

/-- Non-transferability of Step 4 Advertisement (`main.tex:323, 350`): when the confirmation
protocol is special honest-verifier zero knowledge, a capitalist's transcript on any valid
statement `(par, pk_S, pk_N, m, σ)` is distributed identically to the public-input simulation
`sim`, so no third party can distinguish a real advertisement proof from a self-simulated one. -/
theorem system_advertisement_zero_knowledge
    {Par PKS SKS PKN SKN Msg Delta Sig Token CommC ChalC RespC CommD ChalD RespD : Type}
    (INS : InteractiveNominativeScheme Par PKS SKS PKN SKN Msg Delta Sig Token
      CommC ChalC RespC CommD ChalD RespD)
    (sim : (Par × PKS × PKN × Msg × Sig) → ChalC → PMF (CommC × RespC))
    (hzk : INS.ProtocolNonTransferable sim)
    (par : Par) (pkS : PKS) (pkN : PKN) (m : Msg) (σ : Sig) (skN : SKN)
    (hrel : INS.confirmRel par pkS pkN m σ skN) (c : ChalC) :
    INS.confirmProtocol.transcript skN (par, pkS, pkN, m, σ) c =
      sim (par, pkS, pkN, m, σ) c :=
  (hzk.transcript_eq skN (par, pkS, pkN, m, σ) hrel c).symm

end Papers.arxiv_2506_17504
