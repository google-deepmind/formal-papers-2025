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

public import Papers.arxiv_2507_12670.ECDSAIBS
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum.Prime

/-!
# Concrete Elliptic-Curve Witnesses and Formalization-Note Counterexamples

Constructs a concrete prime-order short Weierstrass elliptic curve `E₅ : y² = x³ + 2x + 1` over
`𝔽₅` of prime order `q = 7` with base point `G₅ = (0, 1)`, establishing:

1. **Joint non-vacuity** of `ECDSAParams`, `ECDSAIBSParams`, ECDSA key-recovery verification,
   repaired ECDSA-based IBS verification, and KGC non-eliminability (`ecdsaIbs_nonvacuity`).
2. **Compiled-source discrepancy counterexample 1** (`literal_yFlag_q_half_fails`, `main.tex:249`):
   comparing `R_y` against `q / 2` instead of `p / 2` fails to distinguish `R = (1, 2)` from
   `-R = (1, 3)` on `E₅(𝔽₅)`.
3. **Compiled-source discrepancy counterexample 2** (`literal_keyDer_uses_user_key_fails`,
   `main.tex:306`): using the user key `d` instead of `d_KGC` in `IBS.KeyDer` causes certificate
   recovery to return `P` instead of `P_KGC`, rejecting honest signatures.
4. **Compiled-source discrepancy counterexample 3** (`literal_ibsSign_uses_cert_nonce_fails`,
   `main.tex:311`): dividing by the certificate nonce `r` instead of the signing nonce `r'` in
   `IBS.Sign` causes key recovery to return a wrong point `≠ P`, rejecting honest signatures.

## Main definitions

* `Papers.arxiv_2507_12670.curveE5`: the short Weierstrass curve `y² = x³ + 2x + 1` over `𝔽₅`.
* `Papers.arxiv_2507_12670.basePointE5`: generator `G₅ = (0, 1)` of `E₅(𝔽₅)`.
* `Papers.arxiv_2507_12670.paramsE5`: concrete `ECDSAIBSParams 5 7 (List ℕ) ℕ` instance on `E₅`.

## Main results

* `Papers.arxiv_2507_12670.card_points_curveE5`: `Nat.card curveE5.toAffine.Point = 7`.
* `Papers.arxiv_2507_12670.ecdsaIbs_nonvacuity`: unconditional non-degenerate inhabitation of
  `ECDSAIBSParams`, repaired ECDSA-IBS verification, and `ecdsaIbsVerify_not_mpk_independent`.
* `Papers.arxiv_2507_12670.ecdsaIbsScheme_nonvacuity`: probabilistic `ecdsaIbsScheme`
  non-vacuity witness on `E₅(𝔽₅)`.
* `Papers.arxiv_2507_12670.ecdsaPointCertIBS_nonvacuity`: `certIBS` security reduction and
  KGC domain-separation non-vacuity witness on `E₅(𝔽₅)`.
* `Papers.arxiv_2507_12670.literal_yFlag_q_half_fails`: counterexample to `main.tex:249`.
* `Papers.arxiv_2507_12670.literal_keyDer_uses_user_key_fails`: counterexample to `main.tex:306`.
* `Papers.arxiv_2507_12670.literal_ibsSign_uses_cert_nonce_fails`: counterexample to
  `main.tex:311`.
-/

public section

namespace Papers.arxiv_2507_12670

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Short Weierstrass elliptic curve `E₅ : y² = x³ + 2x + 1` over `𝔽₅` (order `q = 7`). -/
@[expose] def curveE5 : WeierstrassCurve (ZMod 5) :=
  ⟨0, 0, 0, 2, 1⟩

/-- The curve `E₅` is nonsingular over `𝔽₅` (discriminant `Δ = 1 ≠ 0`). -/
theorem curveE5_isElliptic : curveE5.IsElliptic := by
  have hΔ : curveE5.Δ = 1 := by decide
  exact ⟨⟨1, 1, by simp, by simp⟩, hΔ.symm⟩

private lemma equation_curveE5_iff (x y : ZMod 5) :
    curveE5.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 2 * x + 1 := by
  simp [curveE5, WeierstrassCurve.Affine.equation_iff]

private lemma nonsingular_curveE5_of_eq {x y : ZMod 5} (h : y ^ 2 = x ^ 3 + 2 * x + 1) :
    curveE5.toAffine.Nonsingular x y := by
  have _ : curveE5.IsElliptic := curveE5_isElliptic
  exact curveE5.toAffine.equation_iff_nonsingular.mp ((equation_curveE5_iff x y).mpr h)

/-- `E₅(𝔽₅)` has exact cardinality `q = 7`: the six affine points
`(0, 1), (0, 4), (1, 2), (1, 3), (3, 2), (3, 3)` together with the point at infinity. -/
theorem card_points_curveE5 : Nat.card curveE5.toAffine.Point = 7 := by
  have _ : curveE5.IsElliptic := curveE5_isElliptic
  let e1 := curveE5.toAffine.pointEquiv
  let e2 : {xy : ZMod 5 × ZMod 5 // curveE5.toAffine.Equation xy.1 xy.2} ≃
      {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 + 2 * xy.1 + 1} :=
    Equiv.subtypeEquivRight fun xy => equation_curveE5_iff xy.1 xy.2
  have heq : Nat.card curveE5.toAffine.Point =
      Nat.card (Option {xy : ZMod 5 × ZMod 5 // xy.2 ^ 2 = xy.1 ^ 3 + 2 * xy.1 + 1}) :=
    Nat.card_congr (e1.trans e2.optionCongr)
  rw [heq, Nat.card_eq_fintype_card]
  decide

/-- Base point `G₅ = (0, 1)` on `E₅(𝔽₅)`. -/
def basePointE5 : curveE5.toAffine.Point :=
  WeierstrassCurve.Affine.Point.some 0 1 (nonsingular_curveE5_of_eq (by decide))

/-- `G₅ ≠ 0`. -/
theorem basePointE5_ne_zero : basePointE5 ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- Concrete 256-bit point hash on `E₅(𝔽₅)` encoding affine coordinates in bits `96..102` so
distinct curve points map to distinct 160-bit addresses under `rightmost160`. -/
def hashPointE5 (P : curveE5.toAffine.Point) : Cslib.BitString 256 := fun i =>
  match P with
  | .zero => false
  | .some x y _ =>
    if i.val = 96 then decide (x.val % 2 = 1)
    else if i.val = 97 then decide ((x.val / 2) % 2 = 1)
    else if i.val = 98 then decide ((x.val / 4) % 2 = 1)
    else if i.val = 99 then decide (y.val % 2 = 1)
    else if i.val = 100 then decide ((y.val / 2) % 2 = 1)
    else if i.val = 101 then decide ((y.val / 4) % 2 = 1)
    else if i.val = 102 then true
    else false

/-- Concrete message hash `List ℕ → ℤ_7` summing message components modulo 7. -/
def hashMsgE5 (m : List ℕ) : ZMod 7 :=
  (m.sum : ZMod 7)

/-- Concrete certificate message pairing `P || ID` on `E₅(𝔽₅)`. -/
def pairPointIdE5 (P : curveE5.toAffine.Point) (id : ℕ) : List ℕ :=
  match P with
  | .zero => [0, id]
  | .some x y _ => [1, x.val, y.val, id]

/-- Concrete ECDSA-IBS parameters on `E₅(𝔽₅)` (`p = 5`, `q = 7`). -/
def paramsE5 : ECDSAIBSParams 5 7 (List ℕ) ℕ where
  hp_odd := by decide
  hq_odd := by decide
  curve := curveE5
  isElliptic := curveE5_isElliptic
  a1_eq_zero := rfl
  a3_eq_zero := rfl
  card_points := card_points_curveE5
  basePoint := basePointE5
  basePoint_ne_zero := basePointE5_ne_zero
  hashMsg := hashMsgE5
  hashPoint := hashPointE5
  pairPointId := pairPointIdE5

private lemma smul_two_basePointE5 :
    paramsE5.toECDSAParams.smul 2 paramsE5.basePoint =
      WeierstrassCurve.Affine.Point.some 1 3 (nonsingular_curveE5_of_eq (by decide)) := by
  rw [show (2 : ZMod 7) = 1 + 1 by decide, paramsE5.toECDSAParams.add_smul,
    paramsE5.toECDSAParams.one_smul]
  change WeierstrassCurve.Affine.Point.some (W' := curveE5.toAffine) 0 1 _ +
      WeierstrassCurve.Affine.Point.some (W' := curveE5.toAffine) 0 1 _ = _
  have hne : ¬((0 : ZMod 5) = 0 ∧ (1 : ZMod 5) = curveE5.toAffine.negY 0 1) := by
    intro h
    have hneg : curveE5.toAffine.negY 0 1 = 4 := by
      change -(1 : ZMod 5) - 0 * 0 - 0 = 4
      decide
    rw [hneg] at h
    exact absurd h.2 (by decide)
  rw [WeierstrassCurve.Affine.Point.add_some hne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hsl : curveE5.toAffine.slope 0 0 1 1 = 1 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (by
      change (1 : ZMod 5) ≠ -1 - 0 * 0 - 0; decide)]
    simp only [WeierstrassCurve.Affine.negY, curveE5, WeierstrassCurve.toAffine]
    exact (div_eq_iff (by decide)).mpr (by decide)
  constructor
  · change curveE5.toAffine.addX 0 0 (curveE5.toAffine.slope 0 0 1 1) = 1
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addX, curveE5, WeierstrassCurve.toAffine]
    decide
  · change curveE5.toAffine.addY 0 0 1 (curveE5.toAffine.slope 0 0 1 1) = 3
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      curveE5, WeierstrassCurve.toAffine]
    decide

private lemma smul_three_basePointE5 :
    paramsE5.toECDSAParams.smul 3 paramsE5.basePoint =
      WeierstrassCurve.Affine.Point.some 3 3 (nonsingular_curveE5_of_eq (by decide)) := by
  rw [show (3 : ZMod 7) = 2 + 1 by decide, paramsE5.toECDSAParams.add_smul,
    paramsE5.toECDSAParams.one_smul, smul_two_basePointE5]
  change WeierstrassCurve.Affine.Point.some (W' := curveE5.toAffine) 1 3 _ +
      WeierstrassCurve.Affine.Point.some (W' := curveE5.toAffine) 0 1 _ = _
  have hne : ¬((1 : ZMod 5) = 0 ∧ (3 : ZMod 5) = curveE5.toAffine.negY 0 1) := by
    intro h
    exact absurd h.1 (by decide)
  rw [WeierstrassCurve.Affine.Point.add_some hne]
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  have hsl : curveE5.toAffine.slope 1 0 3 1 = 2 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne (by decide)]
    exact (div_eq_iff (by decide)).mpr (by decide)
  constructor
  · change curveE5.toAffine.addX 1 0 (curveE5.toAffine.slope 1 0 3 1) = 3
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addX, curveE5, WeierstrassCurve.toAffine]
    decide
  · change curveE5.toAffine.addY 1 0 3 (curveE5.toAffine.slope 1 0 3 1) = 3
    rw [hsl]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      curveE5, WeierstrassCurve.toAffine]
    decide

private lemma addrOf_some_ne_of_x_ne {x₁ y₁ x₂ y₂ : ZMod 5}
    (h₁ : curveE5.toAffine.Nonsingular x₁ y₁) (h₂ : curveE5.toAffine.Nonsingular x₂ y₂)
    (hx : x₁ ≠ x₂) :
    paramsE5.toECDSAParams.addrOf (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) ≠
      paramsE5.toECDSAParams.addrOf (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
  intro heq
  have hb0 := congrFun heq ⟨0, by omega⟩
  have hb1 := congrFun heq ⟨1, by omega⟩
  have hb2 := congrFun heq ⟨2, by omega⟩
  simp only [ECDSAParams.addrOf_apply, paramsE5, hashPointE5] at hb0 hb1 hb2
  have hval : x₁.val = x₂.val := by
    have hlt1 : x₁.val < 5 := x₁.val_lt
    have hlt2 : x₂.val < 5 := x₂.val_lt
    have h0 : x₁.val % 2 = x₂.val % 2 := by
      have : (x₁.val % 2 = 1) ↔ (x₂.val % 2 = 1) := by simpa using hb0
      omega
    have h1' : (x₁.val / 2) % 2 = (x₂.val / 2) % 2 := by
      have : ((x₁.val / 2) % 2 = 1) ↔ ((x₂.val / 2) % 2 = 1) := by simpa using hb1
      omega
    have h2' : (x₁.val / 4) % 2 = (x₂.val / 4) % 2 := by
      have : ((x₁.val / 4) % 2 = 1) ↔ ((x₂.val / 4) % 2 = 1) := by simpa using hb2
      omega
    omega
  exact hx (ZMod.val_injective 5 hval)

/-! ### Joint Non-Vacuity of ECDSA-IBS and KGC Non-Eliminability -/

/-- **Joint Non-Vacuity Witness on `E₅(𝔽₅)`**:
all domain parameters and hypotheses of repaired ECDSA-based IBS correctness
(`ecdsaIbsVerify_sign`) and KGC non-eliminability (`ecdsaIbsVerify_not_mpk_independent`) hold
simultaneously on the genuine prime-order elliptic curve `E₅(𝔽₅)` (`p = 5`, `q = 7`), with distinct
KGC (`d_KGC = 2`) and user (`d = 3`) keys. -/
theorem ecdsaIbs_nonvacuity :
    (∃ usk ibssig,
      paramsE5.ecdsaIbsKeyDer 2 1 3 2 = some usk ∧
      paramsE5.ecdsaIbsSign usk [2] 3 = some ibssig ∧
      paramsE5.ecdsaIbsVerify (paramsE5.ecdsaIbsSetup 2).2.2 1 ibssig [2] = true) ∧
    (¬∃ V : ℕ → ECDSAIBSSig 5 7 → List ℕ → Bool,
      ∀ addrKgc id ibssig m, paramsE5.ecdsaIbsVerify addrKgc id ibssig m = V id ibssig m) := by
  have hs : (paramsE5.hashMsg (paramsE5.pairPointId
      (paramsE5.toECDSAParams.smul 3 paramsE5.basePoint) 1) +
      (2 : ZMod 7) * xToScalar (1 : ZMod 5)) / 2 ≠ 0 := by
    rw [smul_three_basePointE5]
    refine div_ne_zero ?_ (by decide)
    change ((([1, (3 : ZMod 5).val, (3 : ZMod 5).val, 1].sum : ℕ) : ZMod 7) +
      (2 : ZMod 7) * ((1 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  have hs' : (paramsE5.hashMsg [2] + (3 : ZMod 7) * xToScalar (3 : ZMod 5)) / 3 ≠ 0 := by
    refine div_ne_zero ?_ (by decide)
    change ((([2].sum : ℕ) : ZMod 7) + (3 : ZMod 7) * ((3 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  have hok := paramsE5.ecdsaIbsVerify_sign (dKgc := 2) (d := 3) (r := 2) (r' := 3) (id := 1)
    (m := [2]) smul_two_basePointE5 smul_three_basePointE5
    (by decide) (by decide) hs hs'
  refine ⟨hok, ?_⟩
  obtain ⟨_, ibssig, _, _, hver⟩ := hok
  exact paramsE5.ecdsaIbsVerify_not_mpk_independent ⟨_, 1, ibssig, [2], hver⟩

/-- **Probabilistic Non-Vacuity Witness on `E₅(𝔽₅)`**:
`ecdsaIbsScheme` admits a setup keypair in its support together with derived user key and
signature in the support of `keyDer` and `sign` that pass `verify`. -/
theorem ecdsaIbsScheme_nonvacuity :
    ∃ usk ibssig,
      some usk ∈ (Cslib.ProbComp.eval (paramsE5.ecdsaIbsScheme.keyDer 2 1)).support ∧
      some ibssig ∈ (Cslib.ProbComp.eval (paramsE5.ecdsaIbsScheme.sign (some usk) [2])).support ∧
      paramsE5.ecdsaIbsScheme.verify (paramsE5.ecdsaIbsSetup 2).2.2 1 (some ibssig) [2] = true := by
  have hsetup :
      ((paramsE5.ecdsaIbsSetup 2).2.2, (2 : ZMod 7)) ∈
        (Cslib.ProbComp.eval paramsE5.ecdsaIbsScheme.setup).support := by
    rw [ECDSAIBSParams.ecdsaIbsScheme_setup, ECDSAParams.mem_support_ecdsaKeyGenProb_iff]
    exact paramsE5.ecdsaIbsSetup_snd_snd 2
  have hs : (paramsE5.hashMsg (paramsE5.pairPointId
      (paramsE5.toECDSAParams.smul 3 paramsE5.basePoint) 1) +
      (2 : ZMod 7) * xToScalar (1 : ZMod 5)) / 2 ≠ 0 := by
    rw [smul_three_basePointE5]
    refine div_ne_zero ?_ (by decide)
    change ((([1, (3 : ZMod 5).val, (3 : ZMod 5).val, 1].sum : ℕ) : ZMod 7) +
      (2 : ZMod 7) * ((1 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  have hs' : (paramsE5.hashMsg [2] + (3 : ZMod 7) * xToScalar (3 : ZMod 5)) / 3 ≠ 0 := by
    refine div_ne_zero ?_ (by decide)
    change ((([2].sum : ℕ) : ZMod 7) + (3 : ZMod 7) * ((3 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  exact paramsE5.ecdsaIbsScheme_verify_of_nondegen hsetup 1 smul_two_basePointE5
    smul_three_basePointE5 (by decide) (by decide) hs hs'

/-- `paramsE5.pairPointId` is injective on `(P, id)`. -/
theorem pairPointIdE5_injective : Function.Injective (Function.uncurry paramsE5.pairPointId) := by
  rintro ⟨P₁, id₁⟩ ⟨P₂, id₂⟩ h
  dsimp only [Function.uncurry, paramsE5, pairPointIdE5] at h
  cases P₁ with
  | zero =>
    cases P₂ with
    | zero =>
      simp only [List.cons.injEq] at h
      exact Prod.ext rfl h.2.1
    | some x₂ y₂ _ => simp at h
  | some x₁ y₁ _ =>
    cases P₂ with
    | zero => simp at h
    | some x₂ y₂ _ =>
      simp only [List.cons.injEq] at h
      rcases h with ⟨_, hx, hy, hid, _⟩
      have hx' : x₁ = x₂ := ZMod.val_injective 5 hx
      have hy' : y₁ = y₂ := ZMod.val_injective 5 hy
      subst hx' hy' hid
      rfl

/-- **Non-Vacuity Witness for ECDSA-Point Certificate IBS Security Reduction and Domain
Separation on `E₅(𝔽₅)`**: instantiates `ecdsaPointCertIBS_ufIdCma_le_eufCma` with a concrete
1-query adversary and applies `kgc_cert_msg_disjoint_of_domain_sep` to `paramsE5.pairPointId`. -/
theorem ecdsaPointCertIBS_nonvacuity :
    (∃ A : IBSAdversary paramsE5.curve.toAffine.Point ℕ
        (CertIBSUserKey paramsE5.curve.toAffine.Point (ZMod 7) (Option (ECDSASig 5 7)))
        (List ℕ) (CertIBSSig paramsE5.curve.toAffine.Point (Option (ECDSASig 5 7))),
      (∀ mpk, (A mpk).IsQueryBounded 1) ∧
      (ufIdCmaExperiment
          (certIBS paramsE5.toECDSAParams.ecdsaPointSigScheme paramsE5.pairPointId)
          A).succProbability ≤
        (paramsE5.toECDSAParams.ecdsaPointSigScheme.eufCmaExperiment
          (type1Forger paramsE5.toECDSAParams.ecdsaPointSigScheme
            paramsE5.pairPointId A)).succProbability +
          ((1 : ℕ) : NNReal) *
            (paramsE5.toECDSAParams.ecdsaPointSigScheme.eufCmaExperiment
              (type2Forger paramsE5.toECDSAParams.ecdsaPointSigScheme
                paramsE5.pairPointId 0 A)).succProbability) ∧
    (∀ P id, paramsE5.pairPointId P id ≠ [id]) := by
  let A : IBSAdversary paramsE5.curve.toAffine.Point ℕ
      (CertIBSUserKey paramsE5.curve.toAffine.Point (ZMod 7) (Option (ECDSASig 5 7)))
      (List ℕ) (CertIBSSig paramsE5.curve.toAffine.Point (Option (ECDSASig 5 7))) :=
    fun _ => Cslib.ProbOracleComp.query (IBSQuery.sign 0 [2]) >>= fun σ => pure (1, [3], σ)
  have hQ : ∀ mpk, (A mpk).IsQueryBounded 1 := fun _ =>
    (Cslib.ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      Cslib.OracleComp.IsCostBounded.pure _ 0
  have hbound := paramsE5.ecdsaPointCertIBS_ufIdCma_le_eufCma pairPointIdE5_injective 0 A hQ
  refine ⟨⟨A, hQ, hbound⟩, fun P id => ?_⟩
  let encP : paramsE5.curve.toAffine.Point → List ℕ := fun Q =>
    match Q with
    | .zero => [0]
    | .some x y _ => [1, x.val, y.val]
  have hencP : ∀ Q, encP Q ≠ [] := fun Q => by cases Q <;> simp [encP]
  have hpair : ∀ Q i, paramsE5.pairPointId Q i = encP Q ++ [i] := fun Q i => by
    cases Q <;> simp [paramsE5, pairPointIdE5, encP]
  exact (ECDSAIBSParams.kgc_cert_msg_disjoint_of_domain_sep
    paramsE5 encP hencP (fun i => [i]) hpair P id).1

/-! ### Compiled-Source Discrepancy Counterexamples (Standard Lean Axioms) -/

/-- **Counterexample to `main.tex:249` (`q / 2` recovery flag threshold)**:
on the prime-order elliptic curve `E₅(𝔽₅)` (`p = 5`, `q = 7`), the distinct opposite points
`R = (1, 2)` and `-R = (1, 3)` share the same x-coordinate `1 ∈ 𝔽₅` and both satisfy
`yFlagLiteral 5 7 R_y = false`, so the literal threshold `q / 2` fails to distinguish `R` from
`-R`, whereas the repaired threshold `p / 2` (`yFlag 5`) distinguishes them cleanly. -/
theorem literal_yFlag_q_half_fails :
    ∃ (hR : curveE5.toAffine.Nonsingular 1 2) (hNegR : curveE5.toAffine.Nonsingular 1 3),
      WeierstrassCurve.Affine.Point.some 1 2 hR ≠ WeierstrassCurve.Affine.Point.some 1 3 hNegR ∧
      -WeierstrassCurve.Affine.Point.some 1 2 hR =
        WeierstrassCurve.Affine.Point.some 1 3 hNegR ∧
      yFlagLiteral 5 7 (2 : ZMod 5) = yFlagLiteral 5 7 (3 : ZMod 5) ∧
      yFlag 5 (2 : ZMod 5) ≠ yFlag 5 (3 : ZMod 5) := by
  refine ⟨nonsingular_curveE5_of_eq (by decide), nonsingular_curveE5_of_eq (by decide),
    ?_, ?_, by decide, by decide⟩
  · intro heq
    have hy : (2 : ZMod 5) = 3 := (WeierstrassCurve.Affine.Point.some.injEq .. |>.mp heq).2
    exact absurd hy (by decide)
  · rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1

/-- **Counterexample to `main.tex:306` (`IBS.KeyDer` using user key `d` instead of `d_KGC`)**:
on `E₅(𝔽₅)` with `d_KGC = 2`, `d = 3`, `id = 1`, `r = 2`, `r' = 3`, `m = [2]`, the literal
`main.tex:306` formula `s = (h_ID + d R_x) / r` produces a certificate recovering the user key `P`
instead of `P_KGC`, causing `ecdsaIbsVerify` to return `false` (whereas repaired `ecdsaIbsKeyDer`
returns `true` by `ecdsaIbs_nonvacuity`). -/
theorem literal_keyDer_uses_user_key_fails :
    ∃ usk ibssig,
      paramsE5.ecdsaIbsKeyDerLiteral 2 1 3 2 = some usk ∧
      paramsE5.ecdsaIbsSign usk [2] 3 = some ibssig ∧
      paramsE5.ecdsaIbsVerify (paramsE5.ecdsaIbsSetup 2).2.2 1 ibssig [2] = false := by
  have hs_lit : (paramsE5.hashMsg (paramsE5.pairPointId
      (paramsE5.toECDSAParams.smul 3 paramsE5.basePoint) 1) +
      (3 : ZMod 7) * xToScalar (1 : ZMod 5)) / 2 ≠ 0 := by
    rw [smul_three_basePointE5]
    refine div_ne_zero ?_ (by decide)
    change ((([1, (3 : ZMod 5).val, (3 : ZMod 5).val, 1].sum : ℕ) : ZMod 7) +
      (3 : ZMod 7) * ((1 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  have hs' : (paramsE5.hashMsg [2] + (3 : ZMod 7) * xToScalar (3 : ZMod 5)) / 3 ≠ 0 := by
    refine div_ne_zero ?_ (by decide)
    change ((([2].sum : ℕ) : ZMod 7) + (3 : ZMod 7) * ((3 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  have haddr_ne :
      paramsE5.toECDSAParams.addrOf (paramsE5.toECDSAParams.smul 2 paramsE5.basePoint) ≠
      paramsE5.toECDSAParams.addrOf (paramsE5.toECDSAParams.smul 3 paramsE5.basePoint) := by
    rw [smul_two_basePointE5, smul_three_basePointE5]
    exact addrOf_some_ne_of_x_ne _ _ (by decide)
  obtain ⟨usk, ibssig, hkd, hsg, _, hfail⟩ :=
    paramsE5.ecdsaIbsKeyDerLiteral_recovers_user_key (dKgc := 2) (d := 3) (r := 2) (r' := 3)
      (id := 1) (m := [2]) smul_two_basePointE5 smul_three_basePointE5
      (by decide) (by decide) hs_lit hs' haddr_ne
  exact ⟨usk, ibssig, hkd, hsg, hfail⟩

/-- **Counterexample to `main.tex:311` (`IBS.Sign` dividing by `r` instead of `r'`)**:
on `E₅(𝔽₅)` with repaired `IBS.KeyDer` (`d_KGC = 2`, `d = 3`, `id = 1`, `r = 2`) and signing nonce
`r' = 3 ≠ r`, the literal `main.tex:311` formula `s' = (h + d R'_x) / r` causes key recovery to
recover `(0, 4) ≠ (3, 3) = P` and `ecdsaIbsVerify` to return `false` (whereas repaired
`ecdsaIbsSign` returns `true` by `ecdsaIbs_nonvacuity`). -/
theorem literal_ibsSign_uses_cert_nonce_fails :
    ∃ usk ibssig,
      paramsE5.ecdsaIbsKeyDer 2 1 3 2 = some usk ∧
      paramsE5.ecdsaIbsSignLiteral usk [2] 2 3 = some ibssig ∧
      paramsE5.ecdsaIbsVerify (paramsE5.ecdsaIbsSetup 2).2.2 1 ibssig [2] = false := by
  obtain ⟨usk, _, hkd, _, _⟩ := ecdsaIbs_nonvacuity.1
  have husk_spec : usk.pubKey = paramsE5.toECDSAParams.smul 3 paramsE5.basePoint ∧ usk.sk = 3 := by
    obtain ⟨_, _, rfl⟩ := (paramsE5.ecdsaIbsKeyDer_eq_some_iff 2 1 3 2 usk).mp hkd
    exact ⟨rfl, rfl⟩
  have hnum : paramsE5.hashMsg [2] + usk.sk * xToScalar (3 : ZMod 5) ≠ 0 := by
    rw [husk_spec.2]
    change ((([2].sum : ℕ) : ZMod 7) + (3 : ZMod 7) * ((3 : ZMod 5).val : ZMod 7)) ≠ 0
    decide
  obtain ⟨ibssig, P_wrong, hsg_lit, hrec_wrong, _⟩ :=
    paramsE5.ecdsaIbsSignLiteral_recovers_wrong_key (usk := usk) (m := [2]) (r := 2) (r' := 3)
      (hpub := husk_spec.2 ▸ husk_spec.1) smul_three_basePointE5
      (by decide) (by decide) (by decide) hnum
  obtain ⟨rx', ry', hR', hR'_eq, hibssig_eq⟩ :=
    (paramsE5.ecdsaIbsSignLiteral_eq_some_iff usk [2] 2 3 ibssig).mp hsg_lit
  have hcoords : rx' = 3 ∧ ry' = 3 := by
    have hpt := hR'_eq.symm.trans smul_three_basePointE5
    exact (WeierstrassCurve.Affine.Point.some.injEq ..).mp hpt
  rcases hcoords with ⟨rfl, rfl⟩
  -- Explicitly compute `P_wrong = 6 • G₅ = -G₅ = (0, 4)` so `addrOf P_wrong ≠ addrOf (3 • G₅)`
  have hP_wrong_eq : P_wrong = -basePointE5 := by
    have hrec_explicit :
        paramsE5.toECDSAParams.ecdsaRecover ibssig.sig (paramsE5.hashMsg [2]) =
          some (paramsE5.toECDSAParams.smul 6 paramsE5.basePoint) := by
      rw [hibssig_eq, paramsE5.toECDSAParams.ecdsaRecover_eq_some_iff]
      dsimp only
      have hs'_val : (paramsE5.hashMsg [2] + usk.sk * xToScalar (3 : ZMod 5)) / 2 = 2 := by
        rw [husk_spec.2]
        refine (div_eq_iff (by decide)).mpr ?_
        change ((([2].sum : ℕ) : ZMod 7) + (3 : ZMod 7) * ((3 : ZMod 5).val : ZMod 7)) = 2 * 2
        decide
      have hs'_ne : (paramsE5.hashMsg [2] + usk.sk * xToScalar (3 : ZMod 5)) / 2 ≠ 0 := by
        rw [hs'_val]; decide
      refine ⟨hs'_ne, by decide,
        WeierstrassCurve.Affine.Point.some 3 3 hR',
        paramsE5.toECDSAParams.recoverPoint_some hR' (by decide), ?_⟩
      rw [← hR'_eq, ← paramsE5.toECDSAParams.sub_smul,
        ← paramsE5.toECDSAParams.mul_smul]
      congr 1
      rw [hs'_val]
      have hscalar : (paramsE5.hashMsg [2] : ZMod 7) = 2 := by
        change (([2].sum : ℕ) : ZMod 7) = 2
        decide
      have hrx3 : (xToScalar (q := 7) (3 : ZMod 5) : ZMod 7) = 3 := by decide
      rw [hscalar, hrx3]
      have hdiv2 : (2 : ZMod 7) / 2 = 1 := div_self (by decide)
      rw [hdiv2]
      symm
      rw [mul_comm, ← mul_div_assoc]
      exact (div_eq_iff (by decide)).mpr (by decide)
    have h6 : paramsE5.toECDSAParams.smul 6 paramsE5.basePoint = -basePointE5 := by
      rw [show (6 : ZMod 7) = -1 by decide, paramsE5.toECDSAParams.neg_smul,
        paramsE5.toECDSAParams.one_smul]
      rfl
    exact (Option.some.inj (hrec_wrong.symm.trans hrec_explicit)).trans h6
  have haddr_ibssig : ibssig.addr = paramsE5.toECDSAParams.addrOf usk.pubKey := by
    rw [hibssig_eq]
  refine ⟨usk, ibssig, hkd, hsg_lit, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro hver
  obtain ⟨P1, _, hP1, _, _, haddr1⟩ :=
    (paramsE5.ecdsaIbsVerify_eq_true_iff _ _ _ _).mp hver
  have hP1_eq : P1 = P_wrong := Option.some.inj (hP1.symm.trans hrec_wrong)
  rw [haddr_ibssig, hP1_eq, hP_wrong_eq, husk_spec.1, smul_three_basePointE5] at haddr1
  have hnegG : -basePointE5 =
      WeierstrassCurve.Affine.Point.some 0 4 (nonsingular_curveE5_of_eq (by decide)) := by
    change -WeierstrassCurve.Affine.Point.some (W' := curveE5.toAffine) 0 1 _ = _
    rw [WeierstrassCurve.Affine.Point.neg_some]
    congr 1
  rw [hnegG] at haddr1
  exact addrOf_some_ne_of_x_ne _ _ (by decide) haddr1

end Papers.arxiv_2507_12670
