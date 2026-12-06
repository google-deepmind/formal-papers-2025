module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shogo Murasaki, Kazumasa Omote, Keita
   Emura, "On the Consideration of Vanity Address Generation via Identity-Based Signatures",
   arXiv:2507.12670, https://arxiv.org/abs/2507.12670. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2507_12670.ECDSA
public import Papers.arxiv_2507_12670.GenericIBS
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# ECDSA-Based IBS, Vanity-Address Obstruction, and Proposed System

Formalization of Section 3 (second half), Section 4, and Section 5 of *On the Consideration of
Vanity Address Generation via Identity-Based Signatures* (`arXiv:2507.12670`, `main.tex:296-429`).

We formalize:
1. The instantiation of certificate-based IBS with ECDSA with verification key recovery
   (`main.tex:296-317`), both deterministically with explicit nonces `(r, r')` and
   probabilistically as an `IBSScheme` (`ecdsaIbsScheme`), together with the direct bridge to
   `GenericIBS.certIBS` (`ecdsaPointCertIBS_ufIdCma_le_eufCma`), and the general failure theorems
   for the literal `main.tex:306, 311` formulas (concrete counterexamples on `E(𝔽_5)` are proved
   in `Papers.arxiv_2507_12670.Witnesses`).
2. The paper's main negative result (`main.tex:319-334`): why ECDSA-based IBS cannot directly
   generate vanity addresses — key recovery forces `ID = d • G` (discrete-log extraction and
   bijection with classical ECDSA vanity search), and verification necessarily depends on
   `addr_KGC` (`mpk`), plus concrete 640-bit vs. 256-bit byte-length domain separation
   (`pairPointId64_ne_tx256`).
3. The proposed identity-binding system (`main.tex:336-360`) and efficiency analysis
   (`main.tex:362-429`): arbitrary identity binding, verification factorization into transaction
   verification and transaction-independent certificate verification, security preservation over
   standard Ethereum ECDSA, once-only certificate caching, and amortized gas-cost convergence.

## Main definitions

* `Papers.arxiv_2507_12670.ECDSAIBSParams`: ECDSA parameters extended with `pairPointId`
  encoding `P || ID`.
* `Papers.arxiv_2507_12670.ECDSAIBSSecretKey`, `ECDSAIBSSig`: user signing key `(cert, P, d)`
  and IBS signature `(σ, addr, cert)` (`main.tex:307, 312`).
* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsSetup`, `ecdsaIbsKeyDer`, `ecdsaIbsSign`,
  `ecdsaIbsVerify`, `ecdsaIbsScheme`: deterministic and probabilistic ECDSA-based IBS algorithms
  (`main.tex:300-317`).
* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsKeyDerLiteral`, `ecdsaIbsSignLiteral`:
  literal `main.tex:306, 311` formulas recorded for formalization-note counterexamples.
* `Papers.arxiv_2507_12670.pairPointId64`: 80-byte (640-bit) concrete certificate message
  encoding `P || ID` (`main.tex:427`).
* `Papers.arxiv_2507_12670.ECDSAIBSParams.txVerify`, `certVerify`: decomposed transaction and
  certificate verification predicates corresponding to Listing 1 (`main.tex:376-408`).
* `Papers.arxiv_2507_12670.uncachedBatchCost`, `cachedBatchCost`: verification cost models.

## Main results

* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsVerify_sign`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsScheme_verify_of_nondegen`:
  correctness of the repaired ECDSA-based IBS scheme.
* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaPointCertIBS_ufIdCma_le_eufCma`,
  `Papers.arxiv_2507_12670.ecdsaPointCertIBS_ufIdCma_negligible`:
  UF-ID-CMA → EUF-CMA reduction instantiated from `GenericIBS` for `ecdsaPointSigScheme`.
* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsKeyDerLiteral_recovers_user_key`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsSignLiteral_recovers_wrong_key`:
  general failure theorems for the literal `main.tex:306, 311` formulas.
* `Papers.arxiv_2507_12670.ECDSAIBSParams.key_recovery_forces_dlog`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaRecover_forces_dlog`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.vanityKeyRecoveryEquivClassical`:
  Obstruction 1 — key recovery requires `ID = d • G`, matching classical try-and-error search.
* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsVerify_kgc_unique`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsVerify_not_mpk_independent`:
  Obstruction 2 — verification cannot eliminate the KGC master address `addr_KGC`.
* `Papers.arxiv_2507_12670.pairPointId64_ne_tx256`: unconditional 640-bit vs. 256-bit certificate
  domain separation (`main.tex:321-322, 427`).
* `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsVerify_iff_tx_and_cert`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaVerify_of_ecdsaIbsVerify`,
  `Papers.arxiv_2507_12670.ECDSAIBSParams.ecdsaIbsVerify_batch_iff_once_cert`:
  factorization, security preservation, and once-only certificate caching (`main.tex:353-354, 428`).
* `Papers.arxiv_2507_12670.cached_cost_lt_uncached`,
  `Papers.arxiv_2507_12670.amortized_cost_tendsto`,
  `Papers.arxiv_2507_12670.paper_table1_gas_ratios`:
  batch verification savings, asymptotic convergence, and Table 1 ratios (`main.tex:413-428`).
-/

public section

namespace Papers.arxiv_2507_12670

/-! ### ECDSA-Based IBS Parameters, Keys, and Algorithms (`main.tex:296-317`) -/

/-- Domain parameters for the ECDSA-with-key-recovery IBS scheme (`main.tex:296-317`), extending
`ECDSAParams` with the certificate message encoding `P || ID`. -/
structure ECDSAIBSParams (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (Msg ID : Type)
    extends ECDSAParams p q Msg where
  /-- Encodes a user's ECDSA public key `P` paired with identity `ID` as a message `P || ID`
  (`main.tex:306, 316, 373`). -/
  pairPointId : curve.toAffine.Point → ID → Msg

/-- User secret signing key `sigk_ibs = (cert, P, d)` in the ECDSA-based IBS scheme
(`main.tex:307`). -/
structure ECDSAIBSSecretKey {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {Msg ID : Type}
    (params : ECDSAIBSParams p q Msg ID) where
  /-- KGC certificate `cert = (s, R_x, v)` on `P || ID`. -/
  cert : ECDSASig p q
  /-- User public verification key `P = d • G`. -/
  pubKey : params.curve.toAffine.Point
  /-- User secret signing key `d ∈ ℤ_q`. -/
  sk : ZMod q

/-- Signature `σ_ibs = (σ, addr, cert)` in the ECDSA-based IBS scheme (`main.tex:312`). -/
@[ext]
structure ECDSAIBSSig (p q : ℕ) where
  /-- Transaction ECDSA signature `σ = (s', R'_x, v')` on `M`. -/
  sig : ECDSASig p q
  /-- User Ethereum address `addr = ℬ_{96..255}(H(P))`. -/
  addr : EthAddress
  /-- KGC certificate `cert = (s, R_x, v)` on `P || ID`. -/
  cert : ECDSASig p q
deriving DecidableEq

namespace ECDSAIBSParams

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {Msg ID : Type}
  (params : ECDSAIBSParams p q Msg ID)

/-- `IBS.Setup`: given KGC master secret key `d_KGC`, outputs `(d_KGC, P_KGC, addr_KGC)`
(`main.tex:301-302`). -/
def ecdsaIbsSetup (dKgc : ZMod q) :
    ZMod q × params.curve.toAffine.Point × EthAddress :=
  params.toECDSAParams.ecdsaKeyGen dKgc

/-- The address output of `ecdsaIbsSetup dKgc` is `addrOf (dKgc • G)`. -/
@[simp] theorem ecdsaIbsSetup_snd_snd (dKgc : ZMod q) :
    (params.ecdsaIbsSetup dKgc).2.2 =
      params.toECDSAParams.addrOf (params.toECDSAParams.smul dKgc params.basePoint) := by
  simp [ecdsaIbsSetup]

/-- Repaired `IBS.KeyDer` (`main.tex:305-307`, repairing `d` to `d_KGC` in `s`): generates user key
`P = d • G` and KGC certificate `cert` on `P || ID` using `msk = d_KGC` and nonce `r`. -/
def ecdsaIbsKeyDer (dKgc : ZMod q) (id : ID) (d r : ZMod q) :
    Option (ECDSAIBSSecretKey params) :=
  let P := params.toECDSAParams.smul d params.basePoint
  match params.toECDSAParams.ecdsaSign dKgc (params.pairPointId P id) r with
  | none => none
  | some cert => some ⟨cert, P, d⟩

/-- Literal `IBS.KeyDer` as printed in `main.tex:306`, where the certificate scalar uses the user's
secret key `d` (`s = (h_ID + d R_x) / r`) instead of the master secret key `d_KGC`. -/
def ecdsaIbsKeyDerLiteral (_dKgc : ZMod q) (id : ID) (d r : ZMod q) :
    Option (ECDSAIBSSecretKey params) :=
  let P := params.toECDSAParams.smul d params.basePoint
  match params.toECDSAParams.ecdsaSign d (params.pairPointId P id) r with
  | none => none
  | some cert => some ⟨cert, P, d⟩

/-- Repaired `IBS.Sign` (`main.tex:310-312`, repairing divisor `r` to `r'` in `s'`): computes
`addr = addrOf P`, signs `M` under `d` with nonce `r'`, and outputs `(σ, addr, cert)`. -/
def ecdsaIbsSign (usk : ECDSAIBSSecretKey params) (m : Msg) (r' : ZMod q) :
    Option (ECDSAIBSSig p q) :=
  match params.toECDSAParams.ecdsaSign usk.sk m r' with
  | none => none
  | some σ => some ⟨σ, params.toECDSAParams.addrOf usk.pubKey, usk.cert⟩

/-- Literal `IBS.Sign` as printed in `main.tex:311`, where `s' = (h + d R'_x) / r` divides by the
certificate nonce `r` rather than the signing nonce `r'`. -/
def ecdsaIbsSignLiteral (usk : ECDSAIBSSecretKey params) (m : Msg) (r r' : ZMod q) :
    Option (ECDSAIBSSig p q) :=
  match params.toECDSAParams.smul r' params.basePoint with
  | .zero => none
  | .some rx' ry' _ =>
    let s' := (params.hashMsg m + usk.sk * xToScalar rx') / r
    some ⟨⟨s', rx', yFlag p ry'⟩, params.toECDSAParams.addrOf usk.pubKey, usk.cert⟩

/-- Semantic characterization of `ecdsaIbsKeyDer = some usk`. -/
theorem ecdsaIbsKeyDer_eq_some_iff (dKgc : ZMod q) (id : ID) (d r : ZMod q)
    (usk : ECDSAIBSSecretKey params) :
    params.ecdsaIbsKeyDer dKgc id d r = some usk ↔
      ∃ cert,
        params.toECDSAParams.ecdsaSign dKgc
          (params.pairPointId (params.toECDSAParams.smul d params.basePoint) id) r = some cert ∧
        usk = ⟨cert, params.toECDSAParams.smul d params.basePoint, d⟩ := by
  unfold ecdsaIbsKeyDer
  dsimp only
  cases hc : params.toECDSAParams.ecdsaSign dKgc
      (params.pairPointId (params.toECDSAParams.smul d params.basePoint) id) r with
  | none => simp
  | some cert =>
    simp [eq_comm]

/-- Semantic characterization of `ecdsaIbsSignLiteral = some ibssig`. -/
theorem ecdsaIbsSignLiteral_eq_some_iff (usk : ECDSAIBSSecretKey params) (m : Msg)
    (r r' : ZMod q) (ibssig : ECDSAIBSSig p q) :
    params.ecdsaIbsSignLiteral usk m r r' = some ibssig ↔
      ∃ rx' ry' hR',
        params.toECDSAParams.smul r' params.basePoint =
          WeierstrassCurve.Affine.Point.some rx' ry' hR' ∧
        ibssig = ⟨⟨(params.hashMsg m + usk.sk * xToScalar rx') / r, rx', yFlag p ry'⟩,
          params.toECDSAParams.addrOf usk.pubKey, usk.cert⟩ := by
  unfold ecdsaIbsSignLiteral
  cases hR : params.toECDSAParams.smul r' params.basePoint with
  | zero => simp
  | some rx' ry' hR' =>
    constructor
    · intro h
      injection h with heq
      exact ⟨rx', ry', hR', rfl, heq.symm⟩
    · rintro ⟨rx2, ry2, hR2, hpt, rfl⟩
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hpt
      rcases hpt with ⟨rfl, rfl⟩
      rfl

/-- Transaction verification `ECDSA.Sig.Verify()` from Listing 1 (`main.tex:389-397`). -/
noncomputable def txVerify (addr : EthAddress) (σ : ECDSASig p q) (m : Msg) : Bool :=
  params.toECDSAParams.ecdsaVerify addr σ m

/-- Certificate verification `Cert.Verify()` from Listing 1 (`main.tex:399-407`): checks whether
`cert` is a valid ECDSA-with-key-recovery signature on `P || ID` under `addr_KGC`. -/
noncomputable def certVerify (addrKgc : EthAddress) (P : params.curve.toAffine.Point)
    (id : ID) (cert : ECDSASig p q) : Bool :=
  params.toECDSAParams.ecdsaVerify addrKgc cert (params.pairPointId P id)

/-- `IBS.Verify(addr_KGC, ID, (σ, addr, cert), M)` (`main.tex:315-316`): recovers `P` from
`(σ, H(M))`, recovers `P_KGC` from `(cert, H(P || ID))`, and checks both
`addr_KGC = addrOf P_KGC` and `addr = addrOf P`. -/
noncomputable def ecdsaIbsVerify (addrKgc : EthAddress) (id : ID)
    (ibssig : ECDSAIBSSig p q) (m : Msg) : Bool :=
  match params.toECDSAParams.ecdsaRecover ibssig.sig (params.hashMsg m) with
  | none => false
  | some P =>
    match params.toECDSAParams.ecdsaRecover ibssig.cert
        (params.hashMsg (params.pairPointId P id)) with
    | none => false
    | some P_kgc =>
      decide (addrKgc = params.toECDSAParams.addrOf P_kgc) &&
        decide (ibssig.addr = params.toECDSAParams.addrOf P)

/-- Complete semantic characterization of `ecdsaIbsVerify = true` (`main.tex:315-316`). -/
theorem ecdsaIbsVerify_eq_true_iff (addrKgc : EthAddress) (id : ID)
    (ibssig : ECDSAIBSSig p q) (m : Msg) :
    params.ecdsaIbsVerify addrKgc id ibssig m = true ↔
      ∃ P P_kgc,
        params.toECDSAParams.ecdsaRecover ibssig.sig (params.hashMsg m) = some P ∧
        params.toECDSAParams.ecdsaRecover ibssig.cert
          (params.hashMsg (params.pairPointId P id)) = some P_kgc ∧
        addrKgc = params.toECDSAParams.addrOf P_kgc ∧
        ibssig.addr = params.toECDSAParams.addrOf P := by
  unfold ecdsaIbsVerify
  cases hP : params.toECDSAParams.ecdsaRecover ibssig.sig (params.hashMsg m) with
  | none => simp
  | some P =>
    cases hK : params.toECDSAParams.ecdsaRecover ibssig.cert
        (params.hashMsg (params.pairPointId P id)) with
    | none => simp [hK]
    | some P_kgc =>
      simp [hK]

/-- **Factorization of `IBS.Verify` into `ECDSA.Sig.Verify()` and `Cert.Verify()`**
(`main.tex:349, 353-354, 411`). -/
theorem ecdsaIbsVerify_iff_tx_and_cert (addrKgc : EthAddress) (id : ID)
    (ibssig : ECDSAIBSSig p q) (m : Msg) :
    params.ecdsaIbsVerify addrKgc id ibssig m = true ↔
      ∃ P,
        params.toECDSAParams.ecdsaRecover ibssig.sig (params.hashMsg m) = some P ∧
        ibssig.addr = params.toECDSAParams.addrOf P ∧
        params.certVerify addrKgc P id ibssig.cert = true := by
  rw [params.ecdsaIbsVerify_eq_true_iff]
  simp only [certVerify, ECDSAParams.ecdsaVerify_eq_true_iff]
  constructor
  · rintro ⟨P, P_kgc, hP, hK, haddrK, haddrP⟩
    exact ⟨P, hP, haddrP, P_kgc, hK, haddrK⟩
  · rintro ⟨P, hP, haddrP, P_kgc, hK, haddrK⟩
    exact ⟨P, P_kgc, hP, hK, haddrK, haddrP⟩

/-- **Security Preservation over Ethereum ECDSA (`main.tex:353-354`)**: every signature accepted by
`IBS.Verify` is necessarily a valid Ethereum ECDSA-with-key-recovery signature on `m` under
`ibssig.addr`. -/
theorem ecdsaVerify_of_ecdsaIbsVerify {addrKgc : EthAddress} {id : ID}
    {ibssig : ECDSAIBSSig p q} {m : Msg}
    (h : params.ecdsaIbsVerify addrKgc id ibssig m = true) :
    params.txVerify ibssig.addr ibssig.sig m = true := by
  obtain ⟨P, hP, haddr, _⟩ := (params.ecdsaIbsVerify_iff_tx_and_cert addrKgc id ibssig m).mp h
  exact (params.toECDSAParams.ecdsaVerify_eq_true_iff _ _ _).mpr ⟨P, hP, haddr⟩

/-- **Correctness of the Repaired ECDSA-Based IBS Scheme (`main.tex:300-317`)**:
for any KGC key `dKgc`, any identity `id`, any user key `d`, any message `m`, and valid nonces
`r, r'`, repaired `ecdsaIbsKeyDer` and `ecdsaIbsSign` produce an IBS signature accepted by
`ecdsaIbsVerify`. -/
theorem ecdsaIbsVerify_sign {dKgc d r r' : ZMod q} {id : ID} {m : Msg}
    {rx ry rx' ry' : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    {hR' : params.curve.toAffine.Nonsingular rx' ry'}
    (hR_eq : params.toECDSAParams.smul r params.basePoint =
      WeierstrassCurve.Affine.Point.some rx ry hR)
    (hR'_eq : params.toECDSAParams.smul r' params.basePoint =
      WeierstrassCurve.Affine.Point.some rx' ry' hR')
    (hrxq : xToScalar (q := q) rx ≠ 0) (hrx'q : xToScalar (q := q) rx' ≠ 0)
    (hs : (params.hashMsg (params.pairPointId
      (params.toECDSAParams.smul d params.basePoint) id) + dKgc * xToScalar rx) / r ≠ 0)
    (hs' : (params.hashMsg m + d * xToScalar rx') / r' ≠ 0) :
    ∃ usk ibssig,
      params.ecdsaIbsKeyDer dKgc id d r = some usk ∧
      params.ecdsaIbsSign usk m r' = some ibssig ∧
      params.ecdsaIbsVerify (params.ecdsaIbsSetup dKgc).2.2 id ibssig m = true := by
  let P := params.toECDSAParams.smul d params.basePoint
  obtain ⟨cert, hcert_sign, hcert_rec⟩ :=
    params.toECDSAParams.ecdsaRecover_sign (d := dKgc) (m := params.pairPointId P id)
      hR_eq hrxq hs
  obtain ⟨σ, hσ_sign, hσ_rec⟩ :=
    params.toECDSAParams.ecdsaRecover_sign (d := d) (m := m)
      hR'_eq hrx'q hs'
  refine ⟨⟨cert, P, d⟩, ⟨σ, params.toECDSAParams.addrOf P, cert⟩, ?_, ?_, ?_⟩
  · simp [ecdsaIbsKeyDer, P, hcert_sign]
  · simp [ecdsaIbsSign, hσ_sign]
  · rw [params.ecdsaIbsVerify_eq_true_iff]
    exact ⟨P, params.toECDSAParams.smul dKgc params.basePoint, hσ_rec, hcert_rec,
      params.ecdsaIbsSetup_snd_snd dKgc, rfl⟩

/-- **Arbitrary Identity Binding (`main.tex:339-350`)**: the proposed system binds any arbitrary
identity `id : ID` (requiring no discrete-log or vanity property on `id`) to any valid user keypair
and verifies transactions for it. -/
theorem ecdsaIbs_binds_arbitrary_id (id : ID) {dKgc d r r' : ZMod q} {m : Msg}
    {rx ry rx' ry' : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    {hR' : params.curve.toAffine.Nonsingular rx' ry'}
    (hR_eq : params.toECDSAParams.smul r params.basePoint =
      WeierstrassCurve.Affine.Point.some rx ry hR)
    (hR'_eq : params.toECDSAParams.smul r' params.basePoint =
      WeierstrassCurve.Affine.Point.some rx' ry' hR')
    (hrxq : xToScalar (q := q) rx ≠ 0) (hrx'q : xToScalar (q := q) rx' ≠ 0)
    (hs : (params.hashMsg (params.pairPointId
      (params.toECDSAParams.smul d params.basePoint) id) + dKgc * xToScalar rx) / r ≠ 0)
    (hs' : (params.hashMsg m + d * xToScalar rx') / r' ≠ 0) :
    ∃ usk ibssig,
      params.ecdsaIbsKeyDer dKgc id d r = some usk ∧
      params.ecdsaIbsSign usk m r' = some ibssig ∧
      ibssig.addr = (params.toECDSAParams.ecdsaKeyGen d).2.2 ∧
      params.ecdsaIbsVerify (params.ecdsaIbsSetup dKgc).2.2 id ibssig m = true := by
  obtain ⟨usk, ibssig, hkd, hsg, hver⟩ :=
    params.ecdsaIbsVerify_sign hR_eq hR'_eq hrxq hrx'q hs hs'
  refine ⟨usk, ibssig, hkd, hsg, ?_, hver⟩
  simp only [ecdsaIbsKeyDer] at hkd
  cases hc : params.toECDSAParams.ecdsaSign dKgc
      (params.pairPointId (params.toECDSAParams.smul d params.basePoint) id) r with
  | none => simp [hc] at hkd
  | some cert =>
    simp only [hc, Option.some.injEq] at hkd
    subst hkd
    simp only [ecdsaIbsSign] at hsg
    cases hσ : params.toECDSAParams.ecdsaSign d m r' with
    | none => simp [hσ] at hsg
    | some σ =>
      simp only [hσ, Option.some.injEq] at hsg
      subst hsg
      simp [ECDSAParams.ecdsaKeyGen_snd_snd]

/-! ### General Failure Theorems for Literal `main.tex:306, 311` Formulas -/

/-- **Source Discrepancy Characterization (`main.tex:306`)**: under the literal `IBS.KeyDer`
formula `s = (h_ID + d R_x) / r` using the user's secret key `d` instead of `d_KGC`, certificate
key recovery recovers the user's public key `P = d • G` instead of `P_KGC = d_KGC • G`, causing
`ecdsaIbsVerify` to return `false` whenever `addrOf P ≠ addrOf P_KGC`. -/
theorem ecdsaIbsKeyDerLiteral_recovers_user_key {dKgc d r r' : ZMod q} {id : ID} {m : Msg}
    {rx ry rx' ry' : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    {hR' : params.curve.toAffine.Nonsingular rx' ry'}
    (hR_eq : params.toECDSAParams.smul r params.basePoint =
      WeierstrassCurve.Affine.Point.some rx ry hR)
    (hR'_eq : params.toECDSAParams.smul r' params.basePoint =
      WeierstrassCurve.Affine.Point.some rx' ry' hR')
    (hrxq : xToScalar (q := q) rx ≠ 0) (hrx'q : xToScalar (q := q) rx' ≠ 0)
    (hs_lit : (params.hashMsg (params.pairPointId
      (params.toECDSAParams.smul d params.basePoint) id) + d * xToScalar rx) / r ≠ 0)
    (hs' : (params.hashMsg m + d * xToScalar rx') / r' ≠ 0)
    (haddr_ne : params.toECDSAParams.addrOf (params.toECDSAParams.smul dKgc params.basePoint) ≠
      params.toECDSAParams.addrOf (params.toECDSAParams.smul d params.basePoint)) :
    ∃ usk ibssig,
      params.ecdsaIbsKeyDerLiteral dKgc id d r = some usk ∧
      params.ecdsaIbsSign usk m r' = some ibssig ∧
      params.toECDSAParams.ecdsaRecover ibssig.cert
        (params.hashMsg (params.pairPointId usk.pubKey id)) = some usk.pubKey ∧
      params.ecdsaIbsVerify (params.ecdsaIbsSetup dKgc).2.2 id ibssig m = false := by
  let P := params.toECDSAParams.smul d params.basePoint
  obtain ⟨cert, hcert_sign, hcert_rec⟩ :=
    params.toECDSAParams.ecdsaRecover_sign (d := d) (m := params.pairPointId P id)
      hR_eq hrxq hs_lit
  obtain ⟨σ, hσ_sign, hσ_rec⟩ :=
    params.toECDSAParams.ecdsaRecover_sign (d := d) (m := m)
      hR'_eq hrx'q hs'
  refine ⟨⟨cert, P, d⟩, ⟨σ, params.toECDSAParams.addrOf P, cert⟩, ?_, ?_, hcert_rec, ?_⟩
  · simp [ecdsaIbsKeyDerLiteral, P, hcert_sign]
  · simp [ecdsaIbsSign, hσ_sign]
  · apply Bool.eq_false_iff.mpr
    intro hver
    obtain ⟨P1, P_kgc, hP1, hK, haddrK, _⟩ :=
      (params.ecdsaIbsVerify_eq_true_iff _ _ _ _).mp hver
    have hP1_eq : P1 = P := Option.some.inj (hP1.symm.trans hσ_rec)
    subst hP1_eq
    have hK_eq : P_kgc = P := Option.some.inj (hK.symm.trans hcert_rec)
    subst hK_eq
    rw [params.ecdsaIbsSetup_snd_snd] at haddrK
    exact haddr_ne haddrK

/-- **Source Discrepancy Characterization (`main.tex:311`)**: under the literal `IBS.Sign` formula
`s' = (h + d R'_x) / r` dividing by the certificate nonce `r` instead of the signing nonce `r'`,
key recovery recovers `(((h + d R'_x) * (r' / r) - h) / R'_x) • G`, which differs from `P = d • G`
whenever `r' ≠ r` and `h + d R'_x ≠ 0`. -/
theorem ecdsaIbsSignLiteral_recovers_wrong_key {usk : ECDSAIBSSecretKey params}
    {m : Msg} {r r' : ZMod q} {rx' ry' : ZMod p}
    {hR' : params.curve.toAffine.Nonsingular rx' ry'}
    (hpub : usk.pubKey = params.toECDSAParams.smul usk.sk params.basePoint)
    (hR'_eq : params.toECDSAParams.smul r' params.basePoint =
      WeierstrassCurve.Affine.Point.some rx' ry' hR')
    (hr : r ≠ 0) (hrx'q : xToScalar (q := q) rx' ≠ 0)
    (hr_ne : r' ≠ r) (hnum : params.hashMsg m + usk.sk * xToScalar rx' ≠ 0) :
    ∃ ibssig P_wrong,
      params.ecdsaIbsSignLiteral usk m r r' = some ibssig ∧
      params.toECDSAParams.ecdsaRecover ibssig.sig (params.hashMsg m) = some P_wrong ∧
      P_wrong ≠ usk.pubKey := by
  have hry' : ry' ≠ 0 := params.toECDSAParams.y_ne_zero_of_smul_eq_some hR'_eq
  let h := params.hashMsg m
  let rx'q : ZMod q := xToScalar rx'
  let s' := (h + usk.sk * rx'q) / r
  have hs' : s' ≠ 0 := div_ne_zero hnum hr
  let dWrong : ZMod q := (s' * r' - h) / rx'q
  let P_wrong := params.toECDSAParams.smul dWrong params.basePoint
  refine ⟨⟨⟨s', rx', yFlag p ry'⟩, params.toECDSAParams.addrOf usk.pubKey, usk.cert⟩,
    P_wrong, ?_, ?_, ?_⟩
  · simp [ecdsaIbsSignLiteral, hR'_eq, s', h, rx'q]
  · rw [params.toECDSAParams.ecdsaRecover_eq_some_iff]
    refine ⟨hs', hrx'q, WeierstrassCurve.Affine.Point.some rx' ry' hR',
      params.toECDSAParams.recoverPoint_some hR' hry', ?_⟩
    rw [← hR'_eq, ← params.toECDSAParams.sub_smul, ← params.toECDSAParams.mul_smul]
    dsimp only [P_wrong, dWrong, h, rx'q]
    congr 1
    field_simp [hs', hrx'q]
  · intro heq
    rw [hpub] at heq
    have hd_eq : dWrong = usk.sk := params.toECDSAParams.smul_basePoint_injective heq
    have hmul : s' * r' - h = usk.sk * rx'q := by
      have := congrArg (· * rx'q) hd_eq
      rwa [div_mul_cancel₀ _ hrx'q] at this
    have hsr : s' * r' = h + usk.sk * rx'q := by linear_combination hmul
    have hdiff : (h + usk.sk * rx'q) * (r' - r) = 0 := by
      have hsr' : (h + usk.sk * rx'q) * r' = (h + usk.sk * rx'q) * r := by
        have h1 : s' * r = h + usk.sk * rx'q := div_mul_cancel₀ _ hr
        calc
          (h + usk.sk * rx'q) * r' = (s' * r) * r' := by rw [h1]
          _ = (s' * r') * r := by ring
          _ = (h + usk.sk * rx'q) * r := by rw [hsr]
      linear_combination hsr'
    rcases mul_eq_zero.mp hdiff with hzero | hsub
    · exact hnum hzero
    · exact hr_ne (sub_eq_zero.mp hsub)

/-! ### Negative Result: Impossibility of Direct Vanity Address Generation (`main.tex:319-334`) -/

/-- **Obstruction 1 (Algebraic Key-Recovery Discrete-Log Extraction, `main.tex:324-325`)**:
if a point `idPt ∈ E(𝔽_p)` satisfies the ECDSA key-recovery equation
`idPt = (s' / R'_x) • (R' - (h / s') • G)` with `R' = r' • G`, then setting
`d = (s' r' - h) / R'_x ∈ ℤ_q` gives `idPt = d • G`; conversely, for `r' ≠ 0`, `idPt = d • G`
holds if and only if `s' = (h + d R'_x) / r'`. -/
theorem key_recovery_forces_dlog {idPt : params.curve.toAffine.Point}
    {s' r' h rx'q : ZMod q} (hs' : s' ≠ 0) (hrx'q : rx'q ≠ 0)
    (hrec : idPt = params.toECDSAParams.smul (s' / rx'q)
      (params.toECDSAParams.smul r' params.basePoint -
        params.toECDSAParams.smul (h / s') params.basePoint)) :
    idPt = params.toECDSAParams.smul ((s' * r' - h) / rx'q) params.basePoint ∧
      (r' ≠ 0 → ∀ d : ZMod q,
        idPt = params.toECDSAParams.smul d params.basePoint ↔ s' = (h + d * rx'q) / r') := by
  have hdlog : idPt = params.toECDSAParams.smul ((s' * r' - h) / rx'q) params.basePoint := by
    rw [hrec, ← params.toECDSAParams.sub_smul, ← params.toECDSAParams.mul_smul]
    congr 1
    field_simp [hs', hrx'q]
  refine ⟨hdlog, fun hr' d => ?_⟩
  rw [hdlog]
  constructor
  · intro heq
    have hd_eq : (s' * r' - h) / rx'q = d := params.toECDSAParams.smul_basePoint_injective heq
    have hmul : s' * r' - h = d * rx'q := by
      have := congrArg (· * rx'q) hd_eq
      rwa [div_mul_cancel₀ _ hrx'q] at this
    apply eq_div_of_mul_eq hr'
    linear_combination hmul
  · intro hs'_eq
    congr 1
    rw [hs'_eq]
    field_simp [hr', hrx'q]
    ring

/-- **Obstruction 1 (Signature-Level Extraction, `main.tex:324-325, 330`)**:
whenever an ECDSA signature `σ` recovers a target curve point `idPt` on message `m`, knowing the
nonce discrete logarithm `r'` of the recovered point `R' = r' • G` immediately yields the discrete
logarithm `d = (σ.s * r' - H(m)) / R'_x` satisfying `d • G = idPt`. -/
theorem ecdsaRecover_forces_dlog {σ : ECDSASig p q} {m : Msg}
    {idPt : params.curve.toAffine.Point} {r' : ZMod q}
    (hrec : params.toECDSAParams.ecdsaRecover σ (params.hashMsg m) = some idPt)
    (hR' : params.toECDSAParams.recoverPoint σ.rx σ.v =
      some (params.toECDSAParams.smul r' params.basePoint)) :
    idPt = params.toECDSAParams.smul
      ((σ.s * r' - params.hashMsg m) / xToScalar σ.rx) params.basePoint := by
  obtain ⟨hs, hrxq, R', hpt, hid⟩ :=
    (params.toECDSAParams.ecdsaRecover_eq_some_iff σ (params.hashMsg m) idPt).mp hrec
  have hR'_eq : R' = params.toECDSAParams.smul r' params.basePoint :=
    Option.some.inj (hpt.symm.trans hR')
  rw [hR'_eq] at hid
  exact (params.key_recovery_forces_dlog hs hrxq hid).1

/-- **Obstruction 1 (Bijection with Classical Try-and-Error Vanity Search,
`main.tex:324-325, 330`)**:
for any vanity-address predicate `IsVanity : EthAddress → Prop`, finding a key-recoverable
elliptic-curve identity `(ID, d)` with `ID = d • G` and `IsVanity (addrOf ID)` is in canonical
bijection with classical ECDSA vanity key generation `{ d : ℤ_q // IsVanity (addrOf (d • G)) }`. -/
def vanityKeyRecoveryEquivClassical (IsVanity : EthAddress → Prop) :
    { pair : params.curve.toAffine.Point × ZMod q //
        pair.1 = params.toECDSAParams.smul pair.2 params.basePoint ∧
        IsVanity (params.toECDSAParams.addrOf pair.1) } ≃
    { d : ZMod q // IsVanity (params.toECDSAParams.addrOf
        (params.toECDSAParams.smul d params.basePoint)) } where
  toFun x := ⟨x.1.2, x.2.1 ▸ x.2.2⟩
  invFun d := ⟨(params.toECDSAParams.smul d.1 params.basePoint, d.1), rfl, d.2⟩
  left_inv x := by
    ext
    · exact x.2.1.symm
    · rfl
  right_inv _ := rfl

/-- **Obstruction 2 (Uniqueness of KGC Master Address, `main.tex:325, 332`)**:
any accepted ECDSA-based IBS tuple uniquely determines `addr_KGC`; verification rejects every
distinct `addr'_KGC ≠ addr_KGC`. -/
theorem ecdsaIbsVerify_kgc_unique {addrKgc₁ addrKgc₂ : EthAddress} {id : ID}
    {ibssig : ECDSAIBSSig p q} {m : Msg}
    (h₁ : params.ecdsaIbsVerify addrKgc₁ id ibssig m = true)
    (h₂ : params.ecdsaIbsVerify addrKgc₂ id ibssig m = true) :
    addrKgc₁ = addrKgc₂ := by
  obtain ⟨P₁, K₁, hP₁, hK₁, haddr₁, _⟩ := (params.ecdsaIbsVerify_eq_true_iff _ _ _ _).mp h₁
  obtain ⟨P₂, K₂, hP₂, hK₂, haddr₂, _⟩ := (params.ecdsaIbsVerify_eq_true_iff _ _ _ _).mp h₂
  have hP_eq : P₁ = P₂ := Option.some.inj (hP₁.symm.trans hP₂)
  subst hP_eq
  have hK_eq : K₁ = K₂ := Option.some.inj (hK₁.symm.trans hK₂)
  subst hK_eq
  exact haddr₁.trans haddr₂.symm

/-- **Obstruction 2 (Non-Eliminability of `mpk` / `addr_KGC`, `main.tex:325, 332`)**:
whenever the scheme accepts at least one signature, there is no verification predicate
`V : ID → ECDSAIBSSig p q → Msg → Bool` independent of `addr_KGC` that agrees with
`ecdsaIbsVerify`. -/
theorem ecdsaIbsVerify_not_mpk_independent
    (hex : ∃ addrKgc id ibssig m, params.ecdsaIbsVerify addrKgc id ibssig m = true) :
    ¬∃ V : ID → ECDSAIBSSig p q → Msg → Bool,
      ∀ addrKgc id ibssig m, params.ecdsaIbsVerify addrKgc id ibssig m = V id ibssig m := by
  rintro ⟨V, hV⟩
  obtain ⟨addrKgc, id, ibssig, m, hacc⟩ := hex
  let addrAlt : EthAddress := fun i => !(addrKgc i)
  have hne : addrAlt ≠ addrKgc := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    dsimp only [addrAlt] at h0
    cases hb : addrKgc ⟨0, by omega⟩ <;> simp at h0
  have hacc_alt : params.ecdsaIbsVerify addrAlt id ibssig m = true := by
    rw [hV addrAlt id ibssig m, ← hV addrKgc id ibssig m]
    exact hacc
  exact hne (params.ecdsaIbsVerify_kgc_unique hacc_alt hacc)

/-- **KGC Certificate Domain Separation (`main.tex:321-322, 427`)**:
when `pairPointId` prepends a non-empty encoding `encP P` of the user's public key `P` to the
identity encoding `encId id`, `pairPointId P id` can never collide with `encId id` (even if a
user chooses `ID` to encode a transaction `tx = encId id`), nor with any transaction `tx`
shorter than `encP P` (such as 256-bit transactions vs 512-bit uncompressed points `P`). -/
theorem kgc_cert_msg_disjoint_of_domain_sep {α : Type}
    (params : ECDSAIBSParams p q (List α) ID)
    (encP : params.curve.toAffine.Point → List α)
    (hencP : ∀ P, encP P ≠ [])
    (encId : ID → List α)
    (hpair : ∀ P id, params.pairPointId P id = encP P ++ encId id)
    (P : params.curve.toAffine.Point) (id : ID) :
    params.pairPointId P id ≠ encId id ∧
      ∀ tx : List α, tx.length < (encP P).length → params.pairPointId P id ≠ tx := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hlen := congrArg List.length (heq.symm.trans (hpair P id))
    rw [List.length_append] at hlen
    have hpos : 0 < (encP P).length := List.length_pos_of_ne_nil (hencP P)
    omega
  · intro tx hlt heq
    have hlen := congrArg List.length (heq.symm.trans (hpair P id))
    rw [List.length_append] at hlen
    omega

/-! ### Once-Only Certificate Caching & Transaction Independence (`main.tex:354, 366, 428`) -/

/-- **Certificate Verification Independence from Transactions (`main.tex:230-231, 354, 366, 428`)**:
for any non-empty batch of transactions `txs` all recovering the same user public key `P`,
verifying every IBS signature in the batch is equivalent to verifying the certificate `cert`
**once** plus verifying each transaction via standard Ethereum ECDSA (`txVerify`). -/
theorem ecdsaIbsVerify_batch_iff_once_cert (addrKgc addr : EthAddress)
    (P : params.curve.toAffine.Point) (id : ID) (cert : ECDSASig p q)
    (txs : List (Msg × ECDSASig p q)) (hne : txs ≠ [])
    (hrec : ∀ tx ∈ txs, params.toECDSAParams.ecdsaRecover tx.2 (params.hashMsg tx.1) = some P) :
    (∀ tx ∈ txs, params.ecdsaIbsVerify addrKgc id ⟨tx.2, addr, cert⟩ tx.1 = true) ↔
      params.certVerify addrKgc P id cert = true ∧
        (∀ tx ∈ txs, params.txVerify addr tx.2 tx.1 = true) := by
  constructor
  · intro hall
    obtain ⟨tx0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h0 := hall tx0 List.mem_cons_self
    obtain ⟨P0, hP0, _, hcert⟩ :=
      (params.ecdsaIbsVerify_iff_tx_and_cert addrKgc id ⟨tx0.2, addr, cert⟩ tx0.1).mp h0
    have hP_eq : P0 = P := Option.some.inj (hP0.symm.trans (hrec tx0 List.mem_cons_self))
    subst hP_eq
    exact ⟨hcert, fun tx htx => params.ecdsaVerify_of_ecdsaIbsVerify (hall tx htx)⟩
  · rintro ⟨hcert, hall_tx⟩ tx htx
    rw [params.ecdsaIbsVerify_iff_tx_and_cert]
    have htx_ok := hall_tx tx htx
    obtain ⟨P', hP', haddr⟩ := (params.toECDSAParams.ecdsaVerify_eq_true_iff _ _ _).mp htx_ok
    have hP_eq : P' = P := Option.some.inj (hP'.symm.trans (hrec tx htx))
    subst hP_eq
    exact ⟨P', hP', haddr, hcert⟩

/-! ### Probabilistic `IBSScheme` and Connection to `GenericIBS.certIBS` (`main.tex:293, 296-317`)
-/

/-- Probabilistic `IBS.Setup`: sample `d_KGC ←$ ℤ_q` and output `(addr_KGC, d_KGC)`
(`main.tex:301-302`). -/
def ecdsaIbsSetupProb : Cslib.ProbComp (EthAddress × ZMod q) :=
  params.toECDSAParams.ecdsaKeyGenProb

/-- Probabilistic `IBS.KeyDer`: sample `d ←$ ℤ_q` and `r ←$ ℤ_q`, and compute
`ecdsaIbsKeyDer dKgc id d r` (`main.tex:305-307`). -/
def ecdsaIbsKeyDerProb (dKgc : ZMod q) (id : ID) :
    Cslib.ProbComp (Option (ECDSAIBSSecretKey params)) := do
  let d ← ECDSAParams.sampleScalar (q := q)
  let r ← ECDSAParams.sampleScalar (q := q)
  return params.ecdsaIbsKeyDer dKgc id d r

/-- Probabilistic `IBS.Sign`: sample `r' ←$ ℤ_q` and compute `ecdsaIbsSign usk m r'`
(`main.tex:310-312`). -/
def ecdsaIbsSignProb (usk? : Option (ECDSAIBSSecretKey params)) (m : Msg) :
    Cslib.ProbComp (Option (ECDSAIBSSig p q)) :=
  match usk? with
  | none => pure none
  | some usk => (fun r' => params.ecdsaIbsSign usk m r') <$> ECDSAParams.sampleScalar (q := q)

/-- Verification wrapper for `Option (ECDSAIBSSig p q)`. -/
noncomputable def ecdsaIbsVerifyOpt (addrKgc : EthAddress) (id : ID)
    (σ? : Option (ECDSAIBSSig p q)) (m : Msg) : Bool :=
  match σ? with
  | none => false
  | some σ => params.ecdsaIbsVerify addrKgc id σ m

/-- ECDSA-with-key-recovery IBS packaged as a probabilistic `IBSScheme` (`main.tex:300-317`). -/
noncomputable def ecdsaIbsScheme :
    IBSScheme EthAddress (ZMod q) ID (Option (ECDSAIBSSecretKey params)) Msg
      (Option (ECDSAIBSSig p q)) where
  setup := params.ecdsaIbsSetupProb
  keyDer := params.ecdsaIbsKeyDerProb
  sign := params.ecdsaIbsSignProb
  verify := params.ecdsaIbsVerifyOpt

/-- Semantic characterization of `ecdsaIbsScheme.setup`. -/
@[simp] theorem ecdsaIbsScheme_setup :
    params.ecdsaIbsScheme.setup = params.toECDSAParams.ecdsaKeyGenProb := by
  simp [ecdsaIbsScheme, ecdsaIbsSetupProb]

/-- Support and non-degenerate correctness of the probabilistic `ecdsaIbsScheme`: for any
master keypair `(addrKgc, dKgc)` in `ecdsaIbsScheme.setup`, any identity `id`, any user key `d`,
message `m`, and non-degenerate nonces `r, r'`, honest probabilistic derivation and signing
reach a verifying signature in the support. -/
theorem ecdsaIbsScheme_verify_of_nondegen {addrKgc : EthAddress} {dKgc : ZMod q}
    (hsetup : (addrKgc, dKgc) ∈ (Cslib.ProbComp.eval params.ecdsaIbsScheme.setup).support)
    (id : ID) {d r r' : ZMod q} {m : Msg} {rx ry rx' ry' : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    {hR' : params.curve.toAffine.Nonsingular rx' ry'}
    (hR_eq : params.toECDSAParams.smul r params.basePoint =
      WeierstrassCurve.Affine.Point.some rx ry hR)
    (hR'_eq : params.toECDSAParams.smul r' params.basePoint =
      WeierstrassCurve.Affine.Point.some rx' ry' hR')
    (hrxq : xToScalar (q := q) rx ≠ 0) (hrx'q : xToScalar (q := q) rx' ≠ 0)
    (hs : (params.hashMsg (params.pairPointId
      (params.toECDSAParams.smul d params.basePoint) id) + dKgc * xToScalar rx) / r ≠ 0)
    (hs' : (params.hashMsg m + d * xToScalar rx') / r' ≠ 0) :
    ∃ usk ibssig,
      some usk ∈ (Cslib.ProbComp.eval (params.ecdsaIbsScheme.keyDer dKgc id)).support ∧
      some ibssig ∈ (Cslib.ProbComp.eval (params.ecdsaIbsScheme.sign (some usk) m)).support ∧
      params.ecdsaIbsScheme.verify addrKgc id (some ibssig) m = true := by
  have hsetup' :
      (addrKgc, dKgc) ∈ (Cslib.ProbComp.eval params.toECDSAParams.ecdsaKeyGenProb).support :=
    hsetup
  have haddr : addrKgc =
      params.toECDSAParams.addrOf (params.toECDSAParams.smul dKgc params.basePoint) :=
    (ECDSAParams.mem_support_ecdsaKeyGenProb_iff params.toECDSAParams addrKgc dKgc).mp hsetup'
  obtain ⟨usk, ibssig, hkd, hsg, hver⟩ :=
    params.ecdsaIbsVerify_sign hR_eq hR'_eq hrxq hrx'q hs hs'
  refine ⟨usk, ibssig, ?_, ?_, ?_⟩
  · simp only [ecdsaIbsScheme, ecdsaIbsKeyDerProb, Cslib.ProbComp.eval_bind,
      Cslib.ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨d, ECDSAParams.mem_support_sampleScalar d, r,
      ECDSAParams.mem_support_sampleScalar r, hkd.symm⟩
  · simp only [ecdsaIbsScheme, ecdsaIbsSignProb, Cslib.ProbComp.eval_map,
      PMF.mem_support_map_iff]
    exact ⟨r', ECDSAParams.mem_support_sampleScalar r', hsg⟩
  · simpa [ecdsaIbsScheme, ecdsaIbsVerifyOpt, ← haddr, ecdsaIbsSetup] using hver

/-- **Equivalence with `GenericIBS.certIBS` Verification (`main.tex:289, 296-298, 315-316`)**:
`ecdsaIbsVerify` accepts `(addrKgc, id, ibssig, m)` if and only if recovered points `(P, P_KGC)`
hash to `(ibssig.addr, addrKgc)` and pass the generic `(certIBS ecdsaPointSigScheme pair).verify`
predicate. -/
theorem ecdsaIbsVerify_iff_certIBS (addrKgc : EthAddress) (id : ID)
    (ibssig : ECDSAIBSSig p q) (m : Msg) :
    params.ecdsaIbsVerify addrKgc id ibssig m = true ↔
      ∃ P P_kgc,
        addrKgc = params.toECDSAParams.addrOf P_kgc ∧
        ibssig.addr = params.toECDSAParams.addrOf P ∧
        (certIBS params.toECDSAParams.ecdsaPointSigScheme params.pairPointId).verify
          P_kgc id ⟨some ibssig.sig, P, some ibssig.cert⟩ m = true := by
  rw [params.ecdsaIbsVerify_eq_true_iff]
  simp only [certIBS_verify_eq_true_iff, ECDSAParams.ecdsaPointSigScheme_verify_some]
  constructor
  · rintro ⟨P, P_kgc, hP, hK, haddrK, haddrP⟩
    exact ⟨P, P_kgc, haddrK, haddrP, hK, hP⟩
  · rintro ⟨P, P_kgc, haddrK, haddrP, hK, hP⟩
    exact ⟨P, P_kgc, hP, hK, haddrK, haddrP⟩

/-- **Concrete Security Reduction for ECDSA-Point Certificate IBS (`main.tex:293`)**:
direct instantiation of `certIBS_ufIdCma_le_eufCma` to `ecdsaPointSigScheme` and
`params.pairPointId`. -/
theorem ecdsaPointCertIBS_ufIdCma_le_eufCma [DecidableEq ID] [DecidableEq Msg]
    (hpair : Function.Injective (Function.uncurry params.pairPointId)) (Q' : ℕ)
    (A : IBSAdversary params.curve.toAffine.Point ID
      (CertIBSUserKey params.curve.toAffine.Point (ZMod q) (Option (ECDSASig p q)))
      Msg (CertIBSSig params.curve.toAffine.Point (Option (ECDSASig p q))))
    (hQ : ∀ mpk, (A mpk).IsQueryBounded (Q' + 1)) :
    (ufIdCmaExperiment
        (certIBS params.toECDSAParams.ecdsaPointSigScheme params.pairPointId) A).succProbability ≤
      (params.toECDSAParams.ecdsaPointSigScheme.eufCmaExperiment
        (type1Forger params.toECDSAParams.ecdsaPointSigScheme
          params.pairPointId A)).succProbability +
        ((Q' + 1 : ℕ) : NNReal) *
          (params.toECDSAParams.ecdsaPointSigScheme.eufCmaExperiment
            (type2Forger params.toECDSAParams.ecdsaPointSigScheme
              params.pairPointId Q' A)).succProbability :=
  certIBS_ufIdCma_le_eufCma
    params.toECDSAParams.ecdsaPointSigScheme params.pairPointId hpair Q' A hQ

end ECDSAIBSParams

/-! ### Concrete 640-Bit vs. 256-Bit Certificate Domain Separation (`main.tex:321-322, 427`) -/

/-- Concrete 80-byte (640-bit) certificate message encoding `P || ID` combining the 64-byte
uncompressed curve point `P` and 16-byte (128-bit) identity `ID` (`main.tex:369, 427`). -/
@[expose] def pairPointId64 {p : ℕ} {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) (id : Cslib.Crypto.FixedBytes 16) : List (Fin 256) :=
  encodePoint64 P ++ id.toList

/-- `pairPointId64 P id` always has length 80 bytes (640 bits) (`main.tex:427`). -/
@[simp] theorem length_pairPointId64 {p : ℕ} {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) (id : Cslib.Crypto.FixedBytes 16) :
    (pairPointId64 P id).length = 80 := by
  change (encodePoint64 P ++ id.toList).length = 80
  rw [List.length_append, length_encodePoint64, Cslib.Crypto.FixedBytes.length_toList]

/-- **Unconditional Length-Based Domain Separation (`main.tex:321-322, 427`)**:
no 80-byte (640-bit) KGC certificate payload `P || ID` can ever equal a 32-byte (256-bit)
transaction payload `tx`. -/
theorem pairPointId64_ne_tx256 {p : ℕ} {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) (id : Cslib.Crypto.FixedBytes 16)
    (tx : List (Fin 256)) (htx : tx.length = 32) :
    pairPointId64 P id ≠ tx := by
  intro heq
  have hlen := congrArg List.length heq
  rw [length_pairPointId64, htx] at hlen
  omega

/-- **Asymptotic EUF-CMA → UF-ID-CMA Security for ECDSA-Point Certificate IBS (`main.tex:293`)**:
direct instantiation of `certIBS_ufIdCma_negligible` for a security-parameter-indexed family of
`ECDSAIBSParams`. -/
theorem ecdsaPointCertIBS_ufIdCma_negligible
    {p q : ℕ → ℕ} [∀ n, Fact (p n).Prime] [∀ n, Fact (q n).Prime]
    {Msg ID : ℕ → Type} [∀ n, DecidableEq (ID n)] [∀ n, DecidableEq (Msg n)]
    (params : (n : ℕ) → ECDSAIBSParams (p n) (q n) (Msg n) (ID n))
    (hpair : ∀ n, Function.Injective (Function.uncurry (params n).pairPointId))
    (Q' : ℕ → ℕ)
    (hQpoly : Cslib.PolynomiallyBounded (fun n => Q' n + 1))
    (A : (n : ℕ) → IBSAdversary (params n).curve.toAffine.Point (ID n)
      (CertIBSUserKey (params n).curve.toAffine.Point (ZMod (q n))
        (Option (ECDSASig (p n) (q n))))
      (Msg n)
      (CertIBSSig (params n).curve.toAffine.Point (Option (ECDSASig (p n) (q n)))))
    (hQ : ∀ n mpk, (A n mpk).IsQueryBounded (Q' n + 1))
    (h1 : Cslib.Crypto.Negligible (fun n =>
      ((params n).toECDSAParams.ecdsaPointSigScheme.eufCmaExperiment
        (type1Forger (params n).toECDSAParams.ecdsaPointSigScheme
          (params n).pairPointId (A n))).succProbability))
    (h2 : Cslib.Crypto.Negligible (fun n =>
      ((params n).toECDSAParams.ecdsaPointSigScheme.eufCmaExperiment
        (type2Forger (params n).toECDSAParams.ecdsaPointSigScheme
          (params n).pairPointId (Q' n) (A n))).succProbability)) :
    Cslib.Crypto.Negligible (fun n =>
      (ufIdCmaExperiment
        (certIBS (params n).toECDSAParams.ecdsaPointSigScheme
          (params n).pairPointId) (A n)).succProbability) :=
  certIBS_ufIdCma_negligible
    (fun n => (params n).toECDSAParams.ecdsaPointSigScheme)
    (fun n => (params n).pairPointId)
    hpair Q' hQpoly A hQ h1 h2

/-! ### Section 5: Verification Cost Model, Caching Savings, and Table 1 (`main.tex:362-429`) -/

/-- Total verification cost of `k` IBS transactions without certificate caching: each transaction
runs both `ECDSA.Sig.Verify()` (`cTx`) and `Cert.Verify()` (`cCert`). -/
@[expose] def uncachedBatchCost (cTx cCert k : ℕ) : ℕ :=
  k * (cTx + cCert)

/-- Total verification cost of `k` IBS transactions with once-only certificate caching: `cert` is
verified once (`cCert`), and each of the `k` transactions runs only `ECDSA.Sig.Verify()` (`cTx`)
(`main.tex:230-231, 354, 366, 428`). -/
@[expose] def cachedBatchCost (cTx cCert k : ℕ) : ℕ :=
  cCert + k * cTx

/-- Exact gas savings of once-only certificate caching over `k ≥ 1` transactions:
caching saves `(k - 1) * cCert` gas. -/
theorem cached_cost_add_savings (cTx cCert k : ℕ) (hk : 1 ≤ k) :
    cachedBatchCost cTx cCert k + (k - 1) * cCert = uncachedBatchCost cTx cCert k := by
  simp only [cachedBatchCost, uncachedBatchCost]
  cases k with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

/-- Once-only certificate caching strictly reduces verification cost whenever `k ≥ 2` and
`cCert > 0`. -/
theorem cached_cost_lt_uncached {cTx cCert k : ℕ} (hc : 0 < cCert) (hk : 2 ≤ k) :
    cachedBatchCost cTx cCert k < uncachedBatchCost cTx cCert k := by
  have hsave := cached_cost_add_savings cTx cCert k (by omega)
  have hpos : 0 < (k - 1) * cCert := Nat.mul_pos (by omega) hc
  omega

/-- **Asymptotic Amortized Cost (`main.tex:231, 366, 428`)**: as the number of verified
transactions `k → ∞` for a cached certificate, the amortized per-transaction cost
`(cCert + k · cTx) / k` converges to the plain ECDSA verification cost `cTx`. -/
theorem amortized_cost_tendsto (cTx cCert : ℝ) :
    Filter.Tendsto (fun k : ℕ => (cCert + (k : ℝ) * cTx) / (k : ℝ))
      Filter.atTop (nhds cTx) := by
  have h1 : Filter.Tendsto (fun k : ℕ => cCert / (k : ℝ) + cTx)
      Filter.atTop (nhds (0 + cTx)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  field_simp [hk']

/-- **Table 1 Empirical Gas-Cost Ratios (`main.tex:421, 427`)**: for the measured Solidity gas
costs `cTx = 21849` (`ECDSA.Sig.Verify()`) and `cCert = 26251` (`Cert.Verify()`),
`cCert / cTx` lies within `0.002` of `1.2` and `(cTx + cCert) / cTx` lies within `0.002` of `2.2`.
-/
theorem paper_table1_gas_ratios :
    |(26251 : ℝ) / 21849 - 1.2| < 0.002 ∧
      |((21849 : ℝ) + 26251) / 21849 - 2.2| < 0.002 := by
  constructor <;> norm_num

end Papers.arxiv_2507_12670
