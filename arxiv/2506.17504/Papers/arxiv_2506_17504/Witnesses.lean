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

public import Papers.arxiv_2506_17504.Defs
public import Papers.arxiv_2506_17504.DlinInvisibility
public import Papers.arxiv_2506_17504.GasCost
public import Papers.arxiv_2506_17504.GroupAssignment
public import Papers.arxiv_2506_17504.HanaokaSchuldt
public import Papers.arxiv_2506_17504.WatersSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import Mathlib.Data.ZMod.Basic

/-!
# Concrete Non-Vacuity Witnesses on a Prime-Order Pairing Group Family

This module constructs an explicit prime-order `Cslib.Crypto.PairingGroupFamily` over `ZMod q`
(indexed by prime orders `q`) and proves unconditional, non-degenerate joint witnesses inhabiting
the paper's headline correctness, smart-contract execution, interactive Sigma-protocol, Waters
EUF-CMA reduction, and DLIN invisibility theorems at prime order `q = 7` (`ℓ = 2`, `q_s = 1`,
`2 * q_s * (ℓ + 1) = 6 < 7`).

## Main definitions

* `Papers.arxiv_2506_17504.primeModGroupFamily`: prime-order additive cyclic group family
  `ZMod q` (indexed by `{ q : ℕ // q.Prime }`) with polynomial-time modular operations.
* `Papers.arxiv_2506_17504.primeModPairingFamily`: concrete `PairingGroupFamily` with bilinear
  pairing `(u, v) ↦ u * v` on `ZMod q`.
* `Papers.arxiv_2506_17504.primeDesc7`: concrete prime-order descriptor `q = 7`.

## Main results

* `Papers.arxiv_2506_17504.witness_asymHS_end_to_end`: non-degenerate honest `Sign`, `Receive`,
  `Convert`, `TkVerify`, `Confirm`, and tampered-signature `Disavow` trace on `primeDesc7`.
* `Papers.arxiv_2506_17504.witness_waters_eufCma_nonvacuous`: non-vacuity of `watersScheme`
  correctness and `waters_eufCma_to_asymCdh` on `primeDesc7` (`ℓ = 2`, `q_s = 1`, `6 < 7`).
* `Papers.arxiv_2506_17504.witness_dlin_invisibility_nonvacuous`: non-vacuity of
  `dlinEmbed_valid_of_eq`, `dlinEmbed_invalid_of_ne`, and `asymHS_invisibility_le_asymDlin_add_inv`
  on `primeDesc7`.
* `Papers.arxiv_2506_17504.witness_investment_contract_nonvacuous`: non-degenerate end-to-end
  witness for `honest_system_execution_succeeds` with concrete balances (`1000`, `50`, `200`,
  `500`) using `asymHSScheme` and `watersScheme` on `primeDesc7`.
-/

public section

namespace Papers.arxiv_2506_17504

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete Prime-Order Pairing Group Family over `ZMod q` -/

/-- Prime-order descriptor `{ q : ℕ // q.Prime }`. -/
abbrev PrimeOrderDesc : Type := { q : ℕ // q.Prime }

/-- Binary encoding of prime-order descriptors `{ q : ℕ // q.Prime }`. -/
@[expose] def encPrimeOrderDesc : PrimeOrderDesc ↪ List Bool :=
  (Function.Embedding.subtype _).trans encNat

private theorem computableInPolyTime_primeOrderDesc_val :
    ComputableInPolyTime (Subtype.val : PrimeOrderDesc → ℕ) encPrimeOrderDesc encNat :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Concrete prime-order group family `(ZMod q, +, 1)` indexed by primes `q`. -/
@[expose] def primeModGroupFamily : PrimeOrderGroupFamily where
  Desc := PrimeOrderDesc
  encDesc := encPrimeOrderDesc
  order d := d.1
  prime_order d := d.2
  Carrier d := ZMod d.1
  addCommGroup d := inferInstance
  module d := inferInstance
  generator d := (1 : ZMod d.1)
  card_carrier d := by
    have : NeZero d.1 := ⟨d.2.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card]
  generator_ne_zero d := by
    have : Fact d.1.Prime := ⟨d.2⟩
    exact one_ne_zero
  encode d x := x.val.bits
  encode_injective d x y h := by
    have : NeZero d.1 := ⟨d.2.ne_zero⟩
    exact ZMod.val_injective d.1 (encNat.injective h)
  add p := ((ofBits p.2.1 + ofBits p.2.2) % p.1.1).bits
  add_encode d x y := by
    have : NeZero d.1 := ⟨d.2.ne_zero⟩
    simp only [ofBits_bits, ZMod.val_add]
  smul p := ((p.2.1 * ofBits p.2.2) % p.1.1).bits
  smul_encode d a x := by
    have : NeZero d.1 := ⟨d.2.ne_zero⟩
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := ComputableInPolyTime.of_eq fun _ => rfl
  computableInPolyTime_generator := by
    have h1 : ∀ d : PrimeOrderDesc, ((1 : ZMod d.1).val).bits = (1 : ℕ).bits := fun d => by
      have : NeZero d.1 := ⟨d.2.ne_zero⟩
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt d.2.one_lt]
    simpa only [h1] using
      (ComputableInPolyTime.const (encIn := encPrimeOrderDesc) (encOut := encBits) (1 : ℕ).bits)
  computableInPolyTime_add := by
    have hval : ComputableInPolyTime (Subtype.val : PrimeOrderDesc → ℕ) encPrimeOrderDesc encNat :=
      ComputableInPolyTime.of_eq fun _ => rfl
    dsimp only [encDescBitsPair]
    simpa only [encNat_apply, Function.comp_def] using
      (ComputableInPolyTime.binary_mod'
        (input := encPair encPrimeOrderDesc (encPair encBits encBits))
        (left := fun p => ofBits p.2.1 + ofBits p.2.2) (right := fun p => p.1.1)
        (by fun_prop) (by fun_prop)).encoding_comp
  computableInPolyTime_smul := by
    have hval : ComputableInPolyTime (Subtype.val : PrimeOrderDesc → ℕ) encPrimeOrderDesc encNat :=
      ComputableInPolyTime.of_eq fun _ => rfl
    simpa only [encNat_apply, Function.comp_def] using
      (ComputableInPolyTime.binary_mod'
        (input := encPair encPrimeOrderDesc (encPair encNat encBits))
        (left := fun p => p.2.1 * ofBits p.2.2) (right := fun p => p.1.1)
        (by fun_prop) (by fun_prop)).encoding_comp

/-- Concrete prime-order pairing group family with bilinear pairing `e(u, v) = u * v` on
`ZMod q`. -/
@[expose] def primeModPairingFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator primeModGroupFamily primeModGroupFamily.self
    primeModGroupFamily.self (fun (d : PrimeOrderDesc) (u v : ZMod d.1) => u * v)
    (fun (d : PrimeOrderDesc) (α β : ZMod d.1) => by
      change (α * 1) * (β * 1) = (α * β) * 1
      ring)
    (fun p => ((ofBits p.2.1 * ofBits p.2.2) % p.1.1).bits)
    (fun (d : PrimeOrderDesc) (u v : ZMod d.1) => by
      have : NeZero d.1 := ⟨d.2.ne_zero⟩
      change ((ofBits u.val.bits * ofBits v.val.bits) % d.1).bits = (ZMod.val (u * v)).bits
      rw [ofBits_bits, ofBits_bits, ZMod.val_mul])
    (by
      have hval : ComputableInPolyTime (Subtype.val : PrimeOrderDesc → ℕ) encPrimeOrderDesc
          encNat := ComputableInPolyTime.of_eq fun _ => rfl
      dsimp only [encDescBitsPair, primeModGroupFamily]
      simpa only [encNat_apply, Function.comp_def] using
        (ComputableInPolyTime.binary_mod'
          (input := encPair encPrimeOrderDesc (encPair encBits encBits))
          (left := fun p => ofBits p.2.1 * ofBits p.2.2) (right := fun p => p.1.1)
          (by fun_prop) (by fun_prop)).encoding_comp)

/-- Concrete prime-order descriptor `q = 7`. -/
@[expose] def primeDesc7 : primeModPairingFamily.G₀.Desc :=
  ⟨7, by decide⟩

theorem primeDesc7_order : primeModPairingFamily.G₀.order primeDesc7 = 7 := rfl

/-! ### Non-Degenerate Hash Parameters & Keys at `q = 7, ℓ = 2` -/

/-- Concrete `AsymHashParams` on `primeDesc7` (`q = 7, ℓ = 2`) for `Msg = Fin 2 → Bool`, whose
`H2` does not depend on `pk_S.u0` (so `watersHashZeroProb_eq_inv_order` also applies). -/
@[expose] def witnessHashParams7 :
    AsymHashParams primeModPairingFamily primeDesc7 2 (Fin 2 → Bool) where
  H1 _pkN m := m
  H2 _pkS _σ1 _σ2 m := if m 0 then 2 else 3
  groupBits x := fun i => decide (x = (i.val : ZMod (primeModPairingFamily.G₀.order primeDesc7)) •
    primeModPairingFamily.G₁.generator primeDesc7)

theorem witnessHashParams7_H2_indep (m : Fin 2 → Bool)
    (pk₁ pk₂ : AsymSignerPK primeModPairingFamily primeDesc7 2)
    (σ₁ σ₂ : primeModPairingFamily.G₀.Carrier primeDesc7)
    (_ : pk₁.gS = pk₂.gS) (_ : pk₁.hS = pk₂.hS) (_ : pk₁.u = pk₂.u) :
    witnessHashParams7.H2 pk₁ σ₁ σ₂ m = witnessHashParams7.H2 pk₂ σ₁ σ₂ m :=
  rfl

/-- Concrete non-degenerate signer secret key at `q = 7, ℓ = 2`. -/
@[expose] def witnessSignerSK7 : AsymSignerSK primeModPairingFamily primeDesc7 2 where
  alphaS := 2
  hS := (4 : ZMod (primeModPairingFamily.G₀.order primeDesc7)) •
    primeModPairingFamily.G₁.generator primeDesc7
  u0 := (1 : ZMod (primeModPairingFamily.G₀.order primeDesc7)) •
    primeModPairingFamily.G₁.generator primeDesc7
  u := fun i => ((i.val + 2 : ℕ) : ZMod (primeModPairingFamily.G₀.order primeDesc7)) •
    primeModPairingFamily.G₁.generator primeDesc7

/-- Concrete non-degenerate nominee secret key at `q = 7, ℓ = 2` with
`y₁ = 2, y₂ = 3 ∈ (ZMod 7)ˣ`. -/
@[expose] def witnessNomineeSK7 : AsymNomineeSK primeModPairingFamily primeDesc7 2 where
  alphaN := 3
  v0' := 2
  v' := fun i => ((i.val + 1 : ℕ) : ZMod (primeModPairingFamily.G₀.order primeDesc7))
  y1 := Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide)
  y2 := Units.mkOfMulEqOne (3 : ZMod 7) 5 (by decide)
  hN := (5 : ZMod (primeModPairingFamily.G₀.order primeDesc7)) •
    primeModPairingFamily.G₁.generator primeDesc7
  k := (6 : ZMod (primeModPairingFamily.G₀.order primeDesc7)) •
    primeModPairingFamily.G₁.generator primeDesc7

/-- Concrete 2-bit message `[true, false]`. -/
@[expose] def witnessMsg2 : Fin 2 → Bool :=
  fun i => i.val == 0

/-! ### Joint Non-Vacuity Witnesses for Headline Theorems -/

/-- **End-to-end non-vacuity witness for the modified asymmetric Hanaoka–Schuldt scheme**:
at prime order `q = 7` and `ℓ = 2` with nonzero keys and randomness `(r₀, r, r', s) = (2, 3, 4, 5)`,
the scheme is `Correct`, the honest signing message passes `Receive`, the honest signature passes
`Convert`, `TkVerify`, and `Confirm` (with Sigma-protocol completeness, special soundness, and
special HVZK), and a tampered signature satisfies `asymDisavowRel` and has an explicit linear
`Disavow` witness. -/
theorem witness_asymHS_end_to_end :
    let P := primeModPairingFamily
    let d := primeDesc7
    let hp := witnessHashParams7
    let skS := witnessSignerSK7
    let skN := witnessNomineeSK7
    let m := witnessMsg2
    let δ := asymHSSignDet hp skN.toPK m skS 2
    let σ := asymHSReceiveDet hp skS.toPK m δ skN 3 4 5
    let tk : AsymToken P d :=
      ⟨(skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1, (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2⟩
    let σBad : AsymSignature P d := { σ with sigma3 := σ.sigma3 + P.G₁.generator d }
    (asymHSScheme P d 2 hp).Correct ∧
    asymHSReceiveCheck hp skS.toPK skN.toPK m δ ∧
    asymHSConvertCheck hp skS.toPK m σ skN ∧
    asymHSTkVerify hp skS.toPK skN.toPK m σ tk = true ∧
    asymConfirmRel hp skS.toPK skN.toPK m σ skN.y1 skN.y2 ∧
    (asymConfirmSigma hp (Function.Embedding.refl (ZMod (P.G₀.order d)))).Complete
      (fun w stmt => asymConfirmRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 w.1 w.2) ∧
    asymDisavowRel hp skS.toPK skN.toPK m σBad skN.y1 skN.y2 ∧
    ∃ c z1 z2 : ZMod (P.G₀.order d),
      asymDisavowLinearMap hp (skS.toPK, skN.toPK, m, σBad)
        ((skN.y1, skN.y2), c, (z1, z2)) = asymDisavowTarget P d := by
  intro P d hp skS skN m δ σ tk σBad
  have hcorr : (asymHSScheme P d 2 hp).Correct := asymHSScheme_correct P d 2 hp
  have hrec : asymHSReceiveCheck hp skS.toPK skN.toPK m δ :=
    asymHS_sign_passes_receive hp skS skN.toPK m 2
  have hconv : asymHSConvertCheck hp skS.toPK m σ skN :=
    asymHS_receive_passes_convert hp skS.toPK skN m δ hrec 3 4 5
  have htkv : asymHSTkVerify hp skS.toPK skN.toPK m σ tk = true :=
    (asymHS_tkVerify_iff hp skS.toPK skN m σ tk).mpr ⟨rfl, hconv⟩
  have hconf : asymConfirmRel hp skS.toPK skN.toPK m σ skN.y1 skN.y2 :=
    (asymConfirmRel_iff_convertCheck hp skS.toPK skN m σ).mpr hconv
  have hsigComp := asymConfirmSigma_complete hp (Function.Embedding.refl (ZMod (P.G₀.order d)))
  have hdisavow : asymDisavowRel hp skS.toPK skN.toPK m σBad skN.y1 skN.y2 := by
    have hnot : ¬ asymConfirmRel hp skS.toPK skN.toPK m σBad skN.y1 skN.y2 := by
      intro hbad
      have hbadConv : asymHSConvertCheck hp skS.toPK m σBad skN :=
        (asymConfirmRel_iff_convertCheck hp skS.toPK skN m σBad).mp hbad
      rw [asymHSConvertCheck_iff] at hconv hbadConv
      have hdiff : P.pair d (P.G₀.generator d) (P.G₁.generator d) = 0 := by
        have h1 : P.pair d (P.G₀.generator d) σ.sigma3 +
            P.pair d (P.G₀.generator d) (P.G₁.generator d) =
            P.pair d (P.G₀.generator d) σ.sigma3 := by
          rw [← map_add]
          exact hbadConv.trans hconv.symm
        exact add_left_cancel (h1.trans (add_zero _).symm)
      exact P.pair_generator_ne_zero hdiff
    exact ⟨hconf.1, hconf.2.1, fun heq => hnot ⟨hconf.1, hconf.2.1, heq⟩⟩
  have hlin := (asymDisavow_linear_exists_iff hp (skS.toPK, skN.toPK, m, σBad) skN.y1 skN.y2).mpr
    hdisavow
  exact ⟨hcorr, hrec, hconv, htkv, hconf, hsigComp, hdisavow, hlin⟩

/-- **Non-vacuity witness for Waters EUF-CMA security (`waters_eufCma_to_asymCdh`)**:
at `q = 7, ℓ = 2, q_s = 1`, all hypotheses (`1 ≤ q_s`, `2 * q_s * (ℓ + 1) = 6 < 7`, and query
bound `IsQueryBounded 1`) hold jointly for a concrete 1-query forger `A`, and `watersScheme` is
correct. -/
theorem witness_waters_eufCma_nonvacuous :
    let P := primeModPairingFamily
    let d := primeDesc7
    let A : Signature.Forger (WatersPK P d 2) (Fin 2 → Bool) (WatersSig P d) := fun _pk => do
      let sig ← ProbOracleComp.query witnessMsg2
      return (fun _ => false, sig)
    (watersScheme P d 2).Correct ∧
    1 ≤ (1 : ℕ) ∧
    2 * 1 * (2 + 1) < P.G₀.order d ∧
    (∀ pk, (A pk).IsQueryBounded 1) ∧
    ((watersScheme P d 2).eufCmaExperiment A).succProbability ≤
      ((4 * 1 * (2 + 1) : ℕ) : ℝ≥0) *
        (asymCdhExperiment P d (watersCoCdhReduction P d 2 1 A)).succProbability := by
  intro P d A
  have hord : 2 * 1 * (2 + 1) < P.G₀.order d := by decide
  have hqb : ∀ pk, (A pk).IsQueryBounded 1 := fun _pk =>
    (ProbOracleComp.IsQueryBounded.query witnessMsg2).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0
  exact ⟨watersScheme_correct P d 2, le_rfl, hord, hqb,
    waters_eufCma_to_asymCdh P d 2 1 le_rfl hord A hqb⟩

/-- **Non-vacuity witness for asymmetric DLIN embedding and invisibility**:
at `q = 7, ℓ = 2`, a real DLIN tuple (`a = 2, b = 3, c = 5`) embeds into a valid signature, a
random tuple (`a = 2, b = 3, c = 6 ≠ 5`) embeds into an invalid signature rejected for all tokens,
and `asymHS_invisibility_le_asymDlin_add_inv` holds with exact error term `7⁻¹`. -/
theorem witness_dlin_invisibility_nonvacuous :
    let P := primeModPairingFamily
    let d := primeDesc7
    let hp := witnessHashParams7
    let y1 : (ZMod (P.G₀.order d))ˣ := Units.mkOfMulEqOne (2 : ZMod 7) 4 (by decide)
    let y2 : (ZMod (P.G₀.order d))ˣ := Units.mkOfMulEqOne (3 : ZMod 7) 5 (by decide)
    let pkS : AsymSignerPK P d 2 :=
      ⟨(2 : ZMod (P.G₀.order d)) • P.G₀.generator d, (4 : ZMod (P.G₀.order d)) • P.G₁.generator d,
        (1 : ZMod (P.G₀.order d)) • P.G₁.generator d,
        fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
    let skN : AsymNomineeSK P d 2 :=
      ⟨3, 2, fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)), y1, y2,
        (5 : ZMod (P.G₀.order d)) • P.G₁.generator d,
        (6 : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
    let σReal := dlinEmbedSignature hp 2 1 (fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d)))
      ((4 : ZMod (P.G₀.order d)) • P.G₁.generator d) 3 2
      (fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)))
      ((5 : ZMod (P.G₀.order d)) • P.G₁.generator d)
      ((6 : ZMod (P.G₀.order d)) • P.G₁.generator d)
      witnessMsg2 5 (mkAsymDlinTuple P d y1 y2 2 3 (2 + 3))
    let σRand := dlinEmbedSignature hp 2 1 (fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d)))
      ((4 : ZMod (P.G₀.order d)) • P.G₁.generator d) 3 2
      (fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)))
      ((5 : ZMod (P.G₀.order d)) • P.G₁.generator d)
      ((6 : ZMod (P.G₀.order d)) • P.G₁.generator d)
      witnessMsg2 5 (mkAsymDlinTuple P d y1 y2 2 3 6)
    (asymHSConvertCheck hp pkS witnessMsg2 σReal skN ∧
      asymHSTkVerify hp pkS skN.toPK witnessMsg2 σReal
        ⟨(2 : ZMod (P.G₀.order d)) • P.G₀.generator d,
         (3 : ZMod (P.G₀.order d)) • P.G₀.generator d⟩ = true) ∧
    (¬ asymHSConvertCheck hp pkS witnessMsg2 σRand skN ∧
      ∀ tk, asymHSTkVerify hp pkS skN.toPK witnessMsg2 σRand tk = false) ∧
    watersHashZeroProb P d 2 hp witnessMsg2 = (7 : ℝ≥0)⁻¹ := by
  intro P d hp y1 y2 pkS skN σReal σRand
  have hreal := dlinEmbed_valid_of_eq hp 2 1 (fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d)))
    ((4 : ZMod (P.G₀.order d)) • P.G₁.generator d) 3 2
    (fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)))
    ((5 : ZMod (P.G₀.order d)) • P.G₁.generator d)
    ((6 : ZMod (P.G₀.order d)) • P.G₁.generator d)
    y1 y2 2 3 witnessMsg2 5
  have hne : (6 : ZMod (P.G₀.order d)) ≠ 2 + 3 := by decide
  have hexp :
      let pkS' : AsymSignerPK P d 2 :=
        ⟨(2 : ZMod (P.G₀.order d)) • P.G₀.generator d,
          (4 : ZMod (P.G₀.order d)) • P.G₁.generator d,
          (1 : ZMod (P.G₀.order d)) • P.G₁.generator d,
          fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
      let skN' : AsymNomineeSK P d 2 :=
        ⟨3, 2, fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)), y1, y2,
          (5 : ZMod (P.G₀.order d)) • P.G₁.generator d,
          (6 : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
      let T := mkAsymDlinTuple P d y1 y2 2 3 6
      let mS := hp.H1 skN'.toPK witnessMsg2
      let mN := hp.groupBits (hp.H2 pkS' T.x11a T.x21b witnessMsg2 • P.G₁.generator d +
        (5 : ZMod (P.G₀.order d)) • ((6 : ZMod (P.G₀.order d)) • P.G₁.generator d))
      watersExp 1 (fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d))) mS +
        watersExp 2 (fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d))) mN ≠ 0 := by
    intro pkS' skN' T mS mN
    have hmS : watersExp 1 (fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d))) mS = 3 := by
      rw [watersExp_fin_two]
      dsimp only [mS, hp, witnessHashParams7, witnessMsg2]
      decide
    have hmN_val : hp.H2 pkS' T.x11a T.x21b witnessMsg2 • P.G₁.generator d +
        (5 : ZMod (P.G₀.order d)) • ((6 : ZMod (P.G₀.order d)) • P.G₁.generator d) =
        (4 : ZMod (P.G₀.order d)) • P.G₁.generator d := by
      dsimp only [hp, witnessHashParams7, witnessMsg2]
      rw [smul_smul, ← add_smul]
      congr 1
    have hmN : watersExp 2 (fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d))) mN = 2 := by
      rw [watersExp_fin_two]
      have hmN_eq : mN = hp.groupBits ((4 : ZMod (P.G₀.order d)) • P.G₁.generator d) :=
        congrArg hp.groupBits hmN_val
      rw [hmN_eq]
      dsimp only [hp, witnessHashParams7]
      have h40 : (4 : ZMod (P.G₀.order d)) ≠ 0 := by decide
      have hg : P.G₁.generator d ≠ 0 := P.G₁.generator_ne_zero d
      have h1 : (4 : ZMod (P.G₀.order d)) • P.G₁.generator d ≠ P.G₁.generator d := fun h => by
        have := P.G₁.toFamily.smul_generator_injective d
          (h.trans (one_smul (ZMod (P.G₀.order d)) _).symm)
        exact absurd this (by decide)
      simp only [Fin.val_zero, Nat.cast_zero, zero_smul, Fin.val_one, Nat.cast_one, one_smul,
        smul_eq_zero, h40, hg, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      change (2 : ZMod 7) + (if decide ((4 : ZMod (P.G₀.order d)) • P.G₁.generator d =
          P.G₁.generator d) = true then 2 else 0) = 2
      simp [h1]
    rw [hmS, hmN]
    decide
  have hrand := dlinEmbed_invalid_of_ne hp 2 1 (fun i => ((i.val + 2 : ℕ) : ZMod (P.G₀.order d)))
    ((4 : ZMod (P.G₀.order d)) • P.G₁.generator d) 3 2
    (fun i => ((i.val + 1 : ℕ) : ZMod (P.G₀.order d)))
    ((5 : ZMod (P.G₀.order d)) • P.G₁.generator d)
    ((6 : ZMod (P.G₀.order d)) • P.G₁.generator d)
    y1 y2 2 3 6 hne witnessMsg2 5 hexp
  have hzero := watersHashZeroProb_eq_inv_order P d 2 hp witnessMsg2
    (witnessHashParams7_H2_indep witnessMsg2)
  exact ⟨hreal, hrand, hzero⟩

/-- **End-to-end non-vacuity witness for the smart-contract investment system
(`honest_system_execution_succeeds`)**: instantiates the 6-step protocol with `asymHSScheme` and
`watersScheme` on `primeDesc7` (`q = 7, ℓ = 2`), concrete balances (`initInvestorBal = 1000`,
`initOperatorBal = 50`, `requiredDeposit = 150`, `deposit = 200`, `transferAmount = 500`),
producing final balances `300` and `750` with `transferred = true` and `confirmRel` satisfied. -/
theorem witness_investment_contract_nonvacuous :
    let P := primeModPairingFamily
    let d := primeDesc7
    let NS := asymHSScheme P d 2 witnessHashParams7
    let ecdsa : EcdsaScheme (WatersPK P d 2) (WatersSK P d 2) (Fin 2 → Bool) (WatersSig P d) :=
      watersScheme P d 2
    let cfg : ContractConfig (Fin 2 → Bool) :=
      { requiredDeposit := 150, transferAmount := 500, contractCode := witnessMsg2 }
    ∃ (par : Unit)
      (keysS : AsymSignerPK P d 2 × AsymSignerSK P d 2)
      (keysN : AsymNomineePK P d 2 × AsymNomineeSK P d 2)
      (ecdsaKeys : WatersPK P d 2 × WatersSK P d 2)
      (δ : AsymSignMsg P d) (σ : AsymSignature P d) (tk : AsymToken P d)
      (eSig : WatersSig P d),
      par ∈ (ProbComp.eval NS.setup).support ∧
      keysS ∈ (ProbComp.eval (NS.keyGenS par)).support ∧
      keysN ∈ (ProbComp.eval (NS.keyGenN par)).support ∧
      ecdsaKeys ∈ (ProbComp.eval ecdsa.keyGen).support ∧
      δ ∈ (ProbComp.eval (NS.sign par keysN.1 cfg.contractCode keysS.2)).support ∧
      some σ ∈ (ProbComp.eval (NS.receive par keysS.1 cfg.contractCode δ keysN.2)).support ∧
      some tk ∈ (ProbComp.eval (NS.convert par keysS.1 cfg.contractCode σ keysN.2)).support ∧
      eSig ∈ (ProbComp.eval (ecdsa.sign ecdsaKeys.2 witnessMsg2)).support ∧
      let st₁ := advancePaymentStep (Sig := AsymSignature P d) cfg 1000 50 200
      let st₃ := storeNominativeSig st₁ σ
      let st₆ := executeInvestmentContract NS ecdsa cfg par keysS.1 keysN.1 ecdsaKeys.1
        st₃ tk witnessMsg2 eSig
      NS.confirmRel par keysS.1 keysN.1 cfg.contractCode σ keysN.2 ∧
      st₆.transferred = true ∧
      st₆.investorBalance = 300 ∧
      st₆.operatorBalance = 750 := by
  intro P d NS ecdsa cfg
  have hNS : NS.Correct := asymHSScheme_correct P d 2 witnessHashParams7
  have hEcdsa : ecdsa.Correct := watersScheme_correct P d 2
  obtain ⟨par, hpar⟩ := (ProbComp.eval NS.setup).support_nonempty
  obtain ⟨keysS, hS⟩ := (ProbComp.eval (NS.keyGenS par)).support_nonempty
  obtain ⟨keysN, hN⟩ := (ProbComp.eval (NS.keyGenN par)).support_nonempty
  obtain ⟨ecdsaKeys, hE⟩ := (ProbComp.eval ecdsa.keyGen).support_nonempty
  obtain ⟨δ, hδ⟩ := (ProbComp.eval (NS.sign par keysN.1 cfg.contractCode keysS.2)).support_nonempty
  obtain ⟨σOpt, hσOpt⟩ :=
    (ProbComp.eval (NS.receive par keysS.1 cfg.contractCode δ keysN.2)).support_nonempty
  have hσ_some : σOpt.isSome = true :=
    hNS.receive_some par hpar keysS hS keysN hN cfg.contractCode δ hδ σOpt hσOpt
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp hσ_some
  obtain ⟨tkOpt, htkOpt⟩ :=
    (ProbComp.eval (NS.convert par keysS.1 cfg.contractCode σ keysN.2)).support_nonempty
  have htk_some : tkOpt.isSome = true :=
    hNS.convert_some par hpar keysS hS keysN hN cfg.contractCode δ hδ σ hσOpt tkOpt htkOpt
  obtain ⟨tk, rfl⟩ := Option.isSome_iff_exists.mp htk_some
  obtain ⟨eSig, heSig⟩ := (ProbComp.eval (ecdsa.sign ecdsaKeys.2 witnessMsg2)).support_nonempty
  have hexec := honest_system_execution_succeeds NS hNS ecdsa hEcdsa cfg 1000 50 200
    (by decide) (by decide) hpar hS hN hE hδ hσOpt htkOpt witnessMsg2 heSig
  exact ⟨par, keysS, keysN, ecdsaKeys, δ, σ, tk, eSig,
    hpar, hS, hN, hE, hδ, hσOpt, htkOpt, heSig, hexec⟩

end Papers.arxiv_2506_17504
