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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite

/-!
# ECDSA with Verification Key Recovery

Formalization of Section 2 of *On the Consideration of Vanity Address Generation via
Identity-Based Signatures* (`arXiv:2507.12670`, `main.tex:238-273`).

We define Ethereum-style ECDSA with verification key recovery over a genuine prime-order short
Weierstrass elliptic curve `E / 𝔽_p` (`Mathlib`'s `WeierstrassCurve (ZMod p)` and
`WeierstrassCurve.Affine.Point`), both deterministically with explicit nonce `r ∈ ℤ_q` and
probabilistically as a `Cslib.Crypto.Signature.Scheme` (`ecdsaSigScheme`, `ecdsaPointSigScheme`),
prove the verification equation, key-recovery correctness, signature negation malleability, low-`s`
canonical uniqueness, and connect Ethereum address derivation (`ℬ_{96..255}(H(P))`) to
`Cslib.Crypto.Keccak` and `Cslib.BitString.sndBits`.

## Main definitions

* `Papers.arxiv_2507_12670.EthAddress`: 160-bit Ethereum address (`Cslib.BitString 160`).
* `Papers.arxiv_2507_12670.rightmost160`: rightmost 160-bit truncation `ℬ_{96..255}` of a
  256-bit digest (`Cslib.BitString.sndBits`).
* `Papers.arxiv_2507_12670.keccak256Bytes`, `Papers.arxiv_2507_12670.keccak256Bits`,
  `Papers.arxiv_2507_12670.ethereumAddressOfBytes`, `Papers.arxiv_2507_12670.encodePoint64`,
  `Papers.arxiv_2507_12670.keccakEthHashPoint`: Keccak-256 and rightmost-160-bit Ethereum address
  derivation on `Cslib.Crypto.Keccak`.
* `Papers.arxiv_2507_12670.ECDSAParams`: elliptic curve domain parameters `(E, G, p, q, H, H_pk)`.
* `Papers.arxiv_2507_12670.yFlag`, `Papers.arxiv_2507_12670.yFlagLiteral`: repaired (`p / 2`)
  and literal (`q / 2`, `main.tex:249`) point-recovery y-coordinate flags.
* `Papers.arxiv_2507_12670.ECDSASig`: ECDSA signature tuple `(s, R_x, v)`.
* `Papers.arxiv_2507_12670.ECDSAParams.ecdsaKeyGen`, `ecdsaSign`, `ecdsaRecover`, `ecdsaVerify`,
  `ecdsaSigScheme`, `ecdsaPointSigScheme`: deterministic and probabilistic ECDSA with key
  recovery algorithms (`main.tex:255-261`).

## Main results

* `Papers.arxiv_2507_12670.rightmost160_keccak256Bits`,
  `Papers.arxiv_2507_12670.ECDSAParams.addrOf_eq_of_keccakEthHashPoint`:
  exact bit-level agreement between `rightmost160 ∘ keccak256Bits` and `ethereumAddressOfBytes`.
* `Papers.arxiv_2507_12670.yFlag_neg_eq_not`,
  `Papers.arxiv_2507_12670.yFlagLiteral_fails_of_ne`,
  `Papers.arxiv_2507_12670.ECDSAParams.recoverPoint_some`:
  unique point recovery from `(R_x, v)` under `p / 2` and general refutation of `q / 2` for `p ≠ q`.
* `Papers.arxiv_2507_12670.ECDSAParams.ecdsa_verification_eq`,
  `Papers.arxiv_2507_12670.ECDSAParams.ecdsa_key_recovery_eq`,
  `Papers.arxiv_2507_12670.ECDSAParams.ecdsaVerify_sign`,
  `Papers.arxiv_2507_12670.ECDSAParams.ecdsaSigScheme_verify_of_nondegen`:
  verification equation and full key-recovery correctness (`main.tex:265`).
* `Papers.arxiv_2507_12670.ECDSAParams.ecdsa_verification_eq_neg`,
  `Papers.arxiv_2507_12670.ECDSAParams.ecdsa_malleability_recover`,
  `Papers.arxiv_2507_12670.ECDSAParams.ecdsa_malleability_verify`:
  negation malleability `(s, R_x, v) ↦ (-s, R_x, !v)` (`main.tex:267-269`).
* `Papers.arxiv_2507_12670.ecdsa_lowS_unique`:
  uniqueness of the Ethereum canonical low-`s` representative `0 < s < q / 2 + 1` (`main.tex:267`).
-/

public section

namespace Papers.arxiv_2507_12670

/-! ### Ethereum Addresses and Keccak-256 Truncation -/

/-- A 160-bit Ethereum address (`main.tex:144, 242`). -/
abbrev EthAddress : Type := Cslib.BitString 160

/-- Rightmost 160 bits `ℬ_{96..255}` of a 256-bit hash digest (`main.tex:144, 242`), directly
reusing `Cslib.BitString.sndBits`. -/
@[expose] def rightmost160 (digest : Cslib.BitString 256) : EthAddress :=
  Cslib.BitString.sndBits (a := 96) (b := 160) digest

/-- Reading bit `i` of `rightmost160 digest` reads bit `96 + i` of `digest`. -/
@[simp] theorem rightmost160_apply (digest : Cslib.BitString 256) (i : Fin 160) :
    rightmost160 digest i = digest ⟨96 + i.val, by omega⟩ := rfl

/-- Original Ethereum Keccak-256 byte-oriented digest (1088-bit rate, 512-bit capacity, empty
domain-separation suffix, 32-byte output), reusing `Cslib.Crypto.Keccak.byteSponge`. -/
@[expose] def keccak256Bytes (input : List (Fin 256)) : List (Fin 256) :=
  Cslib.Crypto.Keccak.byteSponge Cslib.Crypto.Keccak.shake256Layout [] input 32

/-- Ethereum Keccak-256 always outputs 32 bytes (256 bits). -/
@[simp] theorem length_keccak256Bytes (input : List (Fin 256)) :
    (keccak256Bytes input).length = 32 :=
  Cslib.Crypto.Keccak.length_byteSponge Cslib.Crypto.Keccak.shake256Layout [] input 32

/-- Rightmost 20 bytes (160 bits) of the Ethereum Keccak-256 digest of `input`. -/
@[expose] def ethereumAddressOfBytes (input : List (Fin 256)) : List (Fin 256) :=
  (keccak256Bytes input).drop 12

/-- Rightmost-20-byte Ethereum address derivation always outputs 20 bytes (160 bits). -/
@[simp] theorem length_ethereumAddressOfBytes (input : List (Fin 256)) :
    (ethereumAddressOfBytes input).length = 20 := by
  simp [ethereumAddressOfBytes]

private lemma bytesToBitsBE_drop (xs : List (Fin 256)) (k : ℕ) :
    Cslib.Crypto.bytesToBitsBE (xs.drop k) =
      (Cslib.Crypto.bytesToBitsBE xs).drop (8 * k) := by
  induction xs generalizing k with
  | nil => simp [Cslib.Crypto.bytesToBitsBE]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hlen : (Cslib.Crypto.byteBitsBE x).length = 8 := by
        simpa [Cslib.Crypto.byteBitsBE] using
          Cslib.BitString.length_binaryWord (show x.val < 2 ^ 8 from x.isLt)
      have hdrop1 : (Cslib.Crypto.byteBitsBE x).drop (8 * (k + 1)) = [] :=
        List.drop_eq_nil_of_le (by omega)
      rw [List.drop_succ_cons, ih, Cslib.Crypto.bytesToBitsBE, List.drop_append, hdrop1,
        List.nil_append, hlen, show 8 * (k + 1) - 8 = 8 * k by omega]

/-- 256-bit Ethereum Keccak-256 digest as a `Cslib.BitString 256`. -/
@[expose] def keccak256Bits (input : List (Fin 256)) : Cslib.BitString 256 :=
  fun i => (Cslib.Crypto.bytesToBitsBE (keccak256Bytes input)).get
    ⟨i.val, by
      rw [Cslib.Crypto.length_bytesToBitsBE, length_keccak256Bytes]
      exact i.isLt⟩

/-- Taking `rightmost160` of `keccak256Bits input` reads the exact 160 bits of
`ethereumAddressOfBytes input`. -/
theorem rightmost160_keccak256Bits (input : List (Fin 256)) (i : Fin 160) :
    rightmost160 (keccak256Bits input) i =
      (Cslib.Crypto.bytesToBitsBE (ethereumAddressOfBytes input)).get
        ⟨i.val, by
          rw [Cslib.Crypto.length_bytesToBitsBE, length_ethereumAddressOfBytes]
          exact i.isLt⟩ := by
  rw [rightmost160_apply, keccak256Bits]
  have hdrop : Cslib.Crypto.bytesToBitsBE (ethereumAddressOfBytes input) =
      (Cslib.Crypto.bytesToBitsBE (keccak256Bytes input)).drop 96 := by
    simpa [ethereumAddressOfBytes] using bytesToBitsBE_drop (keccak256Bytes input) 12
  simp only [hdrop, List.get_eq_getElem, List.getElem_drop]

/-- Standard 64-byte (512-bit) big-endian serialization of an elliptic curve point `(x, y)`
(`main.tex:427`, Ethereum Yellow Paper). -/
@[expose] def encodePoint64 {p : ℕ} {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) : List (Fin 256) :=
  match P with
  | .zero => List.replicate 64 0
  | .some x y _ =>
    (Cslib.Crypto.natToFixedBytesBE 32 x.val).toList ++
      (Cslib.Crypto.natToFixedBytesBE 32 y.val).toList

/-- `encodePoint64 P` always has length 64 bytes (512 bits) (`main.tex:427`). -/
@[simp] theorem length_encodePoint64 {p : ℕ} {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) : (encodePoint64 P).length = 64 := by
  cases P with
  | zero => simp [encodePoint64]
  | some x y _ =>
    change ((Cslib.Crypto.natToFixedBytesBE 32 x.val).toList ++
      (Cslib.Crypto.natToFixedBytesBE 32 y.val).toList).length = 64
    rw [List.length_append, Cslib.Crypto.FixedBytes.length_toList,
      Cslib.Crypto.FixedBytes.length_toList]

/-- Concrete Keccak-256 point hash `P ↦ Keccak256(encodePoint64 P)` (`main.tex:242, 427`). -/
@[expose] def keccakEthHashPoint {p : ℕ} {E : WeierstrassCurve (ZMod p)}
    (P : E.toAffine.Point) : Cslib.BitString 256 :=
  keccak256Bits (encodePoint64 P)

/-! ### Recovery Flags and Canonical Low-`s` Range -/

/-- Repaired y-coordinate recovery flag for `y ∈ 𝔽_p`: indicates whether `y.val > p / 2`
(repairing the `q / 2` threshold typo in `main.tex:249`; see `README.md` Formalization Notes). -/
@[expose] def yFlag (p : ℕ) (y : ZMod p) : Bool :=
  decide (p / 2 < y.val)

/-- Literal y-coordinate recovery flag as written in `main.tex:249`, comparing `y.val` against
`q / 2` rather than `p / 2`. -/
@[expose] def yFlagLiteral (p q : ℕ) (y : ZMod p) : Bool :=
  decide (q / 2 < y.val)

/-- For an odd prime `p` and nonzero `y ∈ 𝔽_p`, the repaired recovery flag `yFlag p` takes opposite
values on `y` and `-y`. -/
theorem yFlag_neg_eq_not {p : ℕ} [Fact p.Prime] (hp_odd : 2 < p) {y : ZMod p} (hy : y ≠ 0) :
    yFlag p (-y) = !(yFlag p y) := by
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  have hval_pos : 0 < y.val := Nat.pos_of_ne_zero fun h => hy ((ZMod.val_eq_zero y).mp h)
  have hval_lt : y.val < p := y.val_lt
  have hneg_val : (-y).val = p - y.val := by
    rw [ZMod.neg_val' y, Nat.mod_eq_of_lt (by omega)]
  simp only [yFlag, hneg_val]
  by_cases h : p / 2 < y.val
  · simp [h, show ¬(p / 2 < p - y.val) by omega]
  · simp [h, show p / 2 < p - y.val by omega]

/-- **General refutation of `main.tex:249` (`q / 2` threshold)**: for any distinct odd primes
`p ≠ q`, there exists nonzero `y ∈ 𝔽_p` with `-y ≠ y` on which `yFlagLiteral p q` takes the
exact same value at `y` and `-y`. -/
theorem yFlagLiteral_fails_of_ne {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp_odd : 2 < p) (hq_odd : 2 < q) (hpq : p ≠ q) :
    ∃ y : ZMod p, y ≠ 0 ∧ -y ≠ y ∧ yFlagLiteral p q (-y) = yFlagLiteral p q y := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_odd1 : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  have hq_odd1 : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
  let k : ℕ := (p - 1) / 2
  let y : ZMod p := (k : ZMod p)
  have hk_pos : 0 < k := by omega
  have hk_lt : k < p := by omega
  have hy_val : y.val = k := ZMod.val_natCast_of_lt hk_lt
  have hy_ne : y ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [hy_val, ZMod.val_zero] at this
    omega
  have hneg_val : (-y).val = p - k := by
    rw [ZMod.neg_val' y, hy_val, Nat.mod_eq_of_lt (by omega)]
  have hneg_ne : -y ≠ y := by
    intro h
    have := congrArg ZMod.val h
    rw [hneg_val, hy_val] at this
    omega
  refine ⟨y, hy_ne, hneg_ne, ?_⟩
  simp only [yFlagLiteral, hneg_val, hy_val]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have h1 : ¬(q / 2 < k) := by omega
    have h2 : ¬(q / 2 < p - k) := by omega
    simp [h1, h2]
  · have h1 : q / 2 < k := by omega
    have h2 : q / 2 < p - k := by omega
    simp [h1, h2]

/-- Ethereum low-`s` canonical predicate `0 < s < q / 2 + 1` (`main.tex:267`). -/
@[expose] def IsLowS (q : ℕ) (s : ZMod q) : Prop :=
  0 < s.val ∧ s.val < q / 2 + 1

/-- For an odd prime `q` and nonzero `s ∈ ℤ_q`, exactly one of `s` and `-s` satisfies the Ethereum
low-`s` canonical condition `0 < s < q / 2 + 1` (`main.tex:267, 270`). -/
theorem ecdsa_lowS_unique {q : ℕ} [Fact q.Prime] (hq_odd : 2 < q) {s : ZMod q} (hs : s ≠ 0) :
    (IsLowS q s ∧ ¬IsLowS q (-s)) ∨ (¬IsLowS q s ∧ IsLowS q (-s)) := by
  have hq_prime : q.Prime := Fact.out
  have hodd : q % 2 = 1 := hq_prime.eq_two_or_odd.resolve_left (by omega)
  have hval_pos : 0 < s.val := Nat.pos_of_ne_zero fun h => hs ((ZMod.val_eq_zero s).mp h)
  have hval_lt : s.val < q := s.val_lt
  have hneg_val : (-s).val = q - s.val := by
    rw [ZMod.neg_val' s, Nat.mod_eq_of_lt (by omega)]
  by_cases h : s.val < q / 2 + 1
  · left
    refine ⟨⟨hval_pos, h⟩, fun hneg => ?_⟩
    have := hneg.2
    omega
  · right
    refine ⟨fun hlow => h hlow.2, ?_⟩
    exact ⟨by omega, by omega⟩

/-! ### ECDSA Domain Parameters and Elliptic Curve Scalar Arithmetic -/

/-- Domain parameters for ECDSA with verification key recovery over a prime-order short Weierstrass
elliptic curve `E / 𝔽_p` (`main.tex`, Section 2, lines 245–262). -/
structure ECDSAParams (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (Msg : Type) where
  /-- The base-field prime `p` is odd (`2 < p`). -/
  hp_odd : 2 < p
  /-- The curve-order prime `q` is odd (`2 < q`). -/
  hq_odd : 2 < q
  /-- Underlying Weierstrass curve `E / 𝔽_p`. -/
  curve : WeierstrassCurve (ZMod p)
  /-- Nonsingularity of `E`. -/
  isElliptic : curve.IsElliptic
  /-- Short-Weierstrass coefficient `a₁ = 0` so `-R = (R_x, -R_y)` (`main.tex:248`). -/
  a1_eq_zero : curve.a₁ = 0
  /-- Short-Weierstrass coefficient `a₃ = 0` so `-R = (R_x, -R_y)` (`main.tex:248`). -/
  a3_eq_zero : curve.a₃ = 0
  /-- The elliptic curve group `E(𝔽_p)` has prime order `q` (`main.tex:245`). -/
  card_points : Nat.card curve.toAffine.Point = q
  /-- Base point `G ∈ E(𝔽_p)` (`main.tex:245`). -/
  basePoint : curve.toAffine.Point
  /-- The base point `G` is nonzero, hence generates `E(𝔽_p)`. -/
  basePoint_ne_zero : basePoint ≠ 0
  /-- Message hash function `H : Msg → ℤ_q` (`main.tex:245`). -/
  hashMsg : Msg → ZMod q
  /-- 256-bit hash function on curve points `P ↦ H(P)` (`main.tex:242, 255`). -/
  hashPoint : curve.toAffine.Point → Cslib.BitString 256

/-- An ECDSA signature with key-recovery flag `(s, R_x, v)` (`main.tex:258`). -/
@[ext]
structure ECDSASig (p q : ℕ) where
  /-- Signature scalar `s ∈ ℤ_q`. -/
  s : ZMod q
  /-- Affine x-coordinate `R_x ∈ 𝔽_p` of the ephemeral point `R = r G`. -/
  rx : ZMod p
  /-- Recovery flag `v` distinguishing `R_y` from `-R_y`. -/
  v : Bool
deriving DecidableEq

/-- The negated (malleated) ECDSA signature `(-s, R_x, !v)` (`main.tex:267`). -/
@[expose] def ECDSASig.negate {p q : ℕ} (σ : ECDSASig p q) : ECDSASig p q :=
  ⟨-σ.s, σ.rx, !σ.v⟩

@[simp] theorem ECDSASig.negate_s {p q : ℕ} (σ : ECDSASig p q) : σ.negate.s = -σ.s := rfl
@[simp] theorem ECDSASig.negate_rx {p q : ℕ} (σ : ECDSASig p q) : σ.negate.rx = σ.rx := rfl
@[simp] theorem ECDSASig.negate_v {p q : ℕ} (σ : ECDSASig p q) : σ.negate.v = !σ.v := rfl

/-- Negating an ECDSA signature twice returns the original signature. -/
@[simp] theorem ECDSASig.negate_negate {p q : ℕ} (σ : ECDSASig p q) :
    σ.negate.negate = σ := by
  ext <;> simp [ECDSASig.negate]

/-- Conversion of a base-field x-coordinate `R_x ∈ 𝔽_p` into a scalar in `ℤ_q` via its canonical
representative in `{0, ..., p - 1}`. -/
@[expose] def xToScalar {p q : ℕ} (x : ZMod p) : ZMod q :=
  (x.val : ZMod q)

namespace ECDSAParams

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {Msg : Type} (params : ECDSAParams p q Msg)

/-- The Ethereum address associated with an elliptic curve point `P ∈ E(𝔽_p)`, defined as
`ℬ_{96..255}(H(P))` (`main.tex:242, 255`). -/
def addrOf (P : params.curve.toAffine.Point) : EthAddress :=
  rightmost160 (params.hashPoint P)

/-- Bit `i` of `params.addrOf P` is bit `96 + i` of `params.hashPoint P`. -/
@[simp] theorem addrOf_apply (P : params.curve.toAffine.Point) (i : Fin 160) :
    params.addrOf P i = params.hashPoint P ⟨96 + i.val, by omega⟩ := by rfl

/-- When `params.hashPoint = keccakEthHashPoint`, `params.addrOf P` agrees bit-for-bit with
the rightmost 20 bytes of `keccak256Bytes (encodePoint64 P)` (`main.tex:242, 427`). -/
theorem addrOf_eq_of_keccakEthHashPoint
    (h : params.hashPoint = keccakEthHashPoint)
    (P : params.curve.toAffine.Point) (i : Fin 160) :
    params.addrOf P i =
      (Cslib.Crypto.bytesToBitsBE (ethereumAddressOfBytes (encodePoint64 P))).get
        ⟨i.val, by
          rw [Cslib.Crypto.length_bytesToBitsBE, length_ethereumAddressOfBytes]
          exact i.isLt⟩ := by
  rw [addrOf, h, keccakEthHashPoint, rightmost160_keccak256Bits]

/-- On the short Weierstrass curve `params.curve`, affine negation satisfies `negY x y = -y`
(`main.tex:248`). -/
theorem negY_eq_neg (x y : ZMod p) : params.curve.toAffine.negY x y = -y := by
  change -y - params.curve.a₁ * x - params.curve.a₃ = -y
  simp [params.a1_eq_zero, params.a3_eq_zero]

/-- If `(x, y)` is nonsingular on `params.curve`, then so is `(x, -y)`. -/
theorem nonsingular_neg_y {x y : ZMod p} (h : params.curve.toAffine.Nonsingular x y) :
    params.curve.toAffine.Nonsingular x (-y) := by
  have hneg := (params.curve.toAffine.nonsingular_neg x y).mpr h
  rwa [params.negY_eq_neg] at hneg

/-- Negating a nonsingular affine point `(x, y)` on `params.curve` yields `(x, -y)`
(`main.tex:248`). -/
theorem neg_some_eq {x y : ZMod p} (h : params.curve.toAffine.Nonsingular x y) :
    -WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x (-y) (params.nonsingular_neg_y h) := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  congr 1
  exact params.negY_eq_neg x y

/-- Every point on `params.curve` has order dividing `q`, so `q • P = 0`. -/
theorem card_nsmul_eq_zero (P : params.curve.toAffine.Point) : q • P = 0 := by
  have hzero : Nat.card params.curve.toAffine.Point • P = 0 := card_nsmul_eq_zero'
  rwa [params.card_points] at hzero

/-- Scalar multiplication of a curve point `P ∈ E(𝔽_p)` by a scalar `k ∈ ℤ_q`. -/
def smul (k : ZMod q) (P : params.curve.toAffine.Point) : params.curve.toAffine.Point :=
  k.val • P

/-- Natural-number multiples reduce modulo `q` on `params.curve`. -/
theorem smul_natCast (n : ℕ) (P : params.curve.toAffine.Point) :
    params.smul (n : ZMod q) P = n • P := by
  unfold smul
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod n q
  calc
    (n % q) • P = (q * (n / q)) • P + (n % q) • P := by
      rw [mul_nsmul', params.card_nsmul_eq_zero, zero_add]
    _ = (q * (n / q) + n % q) • P := (add_nsmul _ _ _).symm
    _ = n • P := by rw [hdiv]

/-- `0 • P = 0`. -/
@[simp] theorem zero_smul (P : params.curve.toAffine.Point) : params.smul 0 P = 0 := by
  simp [smul]

/-- `1 • P = P`. -/
@[simp] theorem one_smul (P : params.curve.toAffine.Point) : params.smul 1 P = P := by
  simpa using params.smul_natCast 1 P

/-- `k • 0 = 0`. -/
@[simp] theorem smul_zero (k : ZMod q) : params.smul k 0 = 0 := by
  simp [smul]

/-- Scalar multiplication distributes over scalar addition: `(a + b) • P = a • P + b • P`. -/
theorem add_smul (a b : ZMod q) (P : params.curve.toAffine.Point) :
    params.smul (a + b) P = params.smul a P + params.smul b P := by
  have hcast : a + b = ((a.val + b.val : ℕ) : ZMod q) := by simp
  rw [hcast, params.smul_natCast, add_nsmul]
  rfl

/-- Scalar multiplication distributes over point addition: `k • (P + Q) = k • P + k • Q`. -/
theorem smul_add (k : ZMod q) (P Q : params.curve.toAffine.Point) :
    params.smul k (P + Q) = params.smul k P + params.smul k Q :=
  nsmul_add P Q k.val

/-- Scalar multiplication is associative: `(a * b) • P = a • (b • P)`. -/
theorem mul_smul (a b : ZMod q) (P : params.curve.toAffine.Point) :
    params.smul (a * b) P = params.smul a (params.smul b P) := by
  have hcast : a * b = ((a.val * b.val : ℕ) : ZMod q) := by simp
  rw [hcast, params.smul_natCast, mul_nsmul']
  rfl

/-- Negating the scalar negates the point: `(-a) • P = -(a • P)`. -/
theorem neg_smul (a : ZMod q) (P : params.curve.toAffine.Point) :
    params.smul (-a) P = -params.smul a P := by
  apply eq_neg_of_add_eq_zero_left
  rw [← params.add_smul, neg_add_cancel, params.zero_smul]

/-- Negating the point negates the scalar multiple: `a • (-P) = -(a • P)`. -/
theorem smul_neg (a : ZMod q) (P : params.curve.toAffine.Point) :
    params.smul a (-P) = -params.smul a P := by
  apply eq_neg_of_add_eq_zero_left
  rw [← params.smul_add, neg_add_cancel, params.smul_zero]

/-- Scalar multiplication distributes over subtraction: `k • (P - Q) = k • P - k • Q`. -/
theorem smul_sub (k : ZMod q) (P Q : params.curve.toAffine.Point) :
    params.smul k (P - Q) = params.smul k P - params.smul k Q := by
  rw [sub_eq_add_neg, params.smul_add, params.smul_neg, ← sub_eq_add_neg]

/-- Subtraction of scalars: `(a - b) • P = a • P - b • P`. -/
theorem sub_smul (a b : ZMod q) (P : params.curve.toAffine.Point) :
    params.smul (a - b) P = params.smul a P - params.smul b P := by
  rw [sub_eq_add_neg, params.add_smul, params.neg_smul, ← sub_eq_add_neg]

/-- The base point `G` has exact additive order `q`. -/
theorem addOrderOf_basePoint : addOrderOf params.basePoint = q := by
  have hdvd : addOrderOf params.basePoint ∣ q :=
    addOrderOf_dvd_of_nsmul_eq_zero (params.card_nsmul_eq_zero params.basePoint)
  have hne1 : addOrderOf params.basePoint ≠ 1 := by
    intro h1
    have hzero : (1 : ℕ) • params.basePoint = 0 :=
      h1 ▸ addOrderOf_nsmul_eq_zero params.basePoint
    exact params.basePoint_ne_zero (by simpa using hzero)
  exact ((Nat.dvd_prime Fact.out).mp hdvd).resolve_left hne1

/-- The discrete-exponentiation map `d ↦ d • G` is injective on `ℤ_q`. -/
theorem smul_basePoint_injective :
    Function.Injective (fun d : ZMod q => params.smul d params.basePoint) := by
  intro d₁ d₂ h
  dsimp only at h
  have hdiff : params.smul (d₁ - d₂) params.basePoint = 0 := by
    rw [params.sub_smul, h, sub_self]
  have hdvd : addOrderOf params.basePoint ∣ (d₁ - d₂).val :=
    addOrderOf_dvd_of_nsmul_eq_zero hdiff
  rw [params.addOrderOf_basePoint] at hdvd
  have hval : (d₁ - d₂).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (d₁ - d₂).val_lt
  exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hval)

/-- Since `E(𝔽_p)` has prime order `q` and `G ≠ 0`, `d ↦ d • G` is bijective from `ℤ_q` onto
`E(𝔽_p)`. -/
theorem smul_basePoint_bijective :
    Function.Bijective (fun d : ZMod q => params.smul d params.basePoint) := by
  have hfin : Finite params.curve.toAffine.Point :=
    Nat.finite_of_card_ne_zero (params.card_points.symm ▸ (Fact.out : q.Prime).ne_zero)
  have _ : Fintype params.curve.toAffine.Point := Fintype.ofFinite _
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨params.smul_basePoint_injective, ?_⟩
  rw [ZMod.card, ← Nat.card_eq_fintype_card, params.card_points]

/-- Every point `P ∈ E(𝔽_p)` admits a unique discrete logarithm `d ∈ ℤ_q` with `d • G = P`. -/
theorem existsUnique_dlog (P : params.curve.toAffine.Point) :
    ∃! d : ZMod q, params.smul d params.basePoint = P :=
  params.smul_basePoint_bijective.existsUnique P

/-! ### Unique Point Recovery from `(R_x, v)` -/

/-- Two nonsingular affine points with the same x-coordinate, nonzero y-coordinate, and equal
repaired recovery flags `yFlag p` must be equal. -/
theorem point_eq_of_x_yFlag {x y₁ y₂ : ZMod p}
    (h₁ : params.curve.toAffine.Nonsingular x y₁)
    (h₂ : params.curve.toAffine.Nonsingular x y₂)
    (hy₂ : y₂ ≠ 0) (hv : yFlag p y₁ = yFlag p y₂) :
    WeierstrassCurve.Affine.Point.some x y₁ h₁ = WeierstrassCurve.Affine.Point.some x y₂ h₂ := by
  have hy_cases : y₁ = y₂ ∨ y₁ = -y₂ := by
    have hraw := WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl
    rwa [params.negY_eq_neg] at hraw
  rcases hy_cases with rfl | rfl
  · rfl
  · exfalso
    rw [yFlag_neg_eq_not params.hp_odd hy₂] at hv
    cases hb : yFlag p y₂ <;> simp [hb] at hv

/-- Recover the unique nonsingular affine point `R = (R_x, R_y)` with `R_y ≠ 0` and
`yFlag p R_y = v`, returning `none` if no such point exists. -/
noncomputable def recoverPoint (rx : ZMod p) (v : Bool) : Option params.curve.toAffine.Point := by
  classical
  exact (List.finRange p).findSome? fun i =>
    if h : params.curve.toAffine.Nonsingular rx (i.val : ZMod p) ∧
        (i.val : ZMod p) ≠ 0 ∧ yFlag p (i.val : ZMod p) = v then
      some (WeierstrassCurve.Affine.Point.some rx (i.val : ZMod p) h.1)
    else
      none

/-- Complete semantic characterization of `recoverPoint`: it returns `some P` if and only if `P` is
an affine point `(rx, y)` with `y ≠ 0` and `yFlag p y = v`. -/
theorem recoverPoint_eq_some_iff (rx : ZMod p) (v : Bool) (P : params.curve.toAffine.Point) :
    params.recoverPoint rx v = some P ↔
      ∃ (y : ZMod p) (h : params.curve.toAffine.Nonsingular rx y),
        P = WeierstrassCurve.Affine.Point.some rx y h ∧ y ≠ 0 ∧ yFlag p y = v := by
  classical
  constructor
  · intro hrec
    unfold recoverPoint at hrec
    obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some hrec
    split_ifs at hi with hcond
    · injection hi with hP
      exact ⟨(i.val : ZMod p), hcond.1, hP.symm, hcond.2.1, hcond.2.2⟩
  · rintro ⟨y, hns, rfl, hy, hv⟩
    unfold recoverPoint
    have hmem : (⟨y.val, y.val_lt⟩ : Fin p) ∈ List.finRange p := List.mem_finRange _
    have hnotnone :
        ((List.finRange p).findSome? fun i : Fin p =>
          if h : params.curve.toAffine.Nonsingular rx (i.val : ZMod p) ∧
              (i.val : ZMod p) ≠ 0 ∧ yFlag p (i.val : ZMod p) = v then
            some (WeierstrassCurve.Affine.Point.some rx (i.val : ZMod p) h.1)
          else none) ≠ none := by
      intro hnone
      have hspec := List.findSome?_eq_none_iff.mp hnone ⟨y.val, y.val_lt⟩ hmem
      have hycast : ((⟨y.val, y.val_lt⟩ : Fin p).val : ZMod p) = y := ZMod.natCast_zmod_val y
      dsimp only at hspec
      rw [hycast] at hspec
      simp [hns, hy, hv] at hspec
    cases hres : (List.finRange p).findSome? (fun i : Fin p =>
        if h : params.curve.toAffine.Nonsingular rx (i.val : ZMod p) ∧
            (i.val : ZMod p) ≠ 0 ∧ yFlag p (i.val : ZMod p) = v then
          some (WeierstrassCurve.Affine.Point.some rx (i.val : ZMod p) h.1)
        else none) with
    | none => exact absurd hres hnotnone
    | some Q =>
      obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hres
      split_ifs at hj with hcond
      · injection hj with hQ
        rw [← hQ]
        exact congrArg some (params.point_eq_of_x_yFlag hcond.1 hns hy (hcond.2.2.trans hv.symm))

/-- Recovering from `(rx, yFlag p ry)` returns the original affine point `(rx, ry)` whenever
`ry ≠ 0`. -/
theorem recoverPoint_some {rx ry : ZMod p}
    (h : params.curve.toAffine.Nonsingular rx ry) (hry : ry ≠ 0) :
    params.recoverPoint rx (yFlag p ry) = some (WeierstrassCurve.Affine.Point.some rx ry h) :=
  (params.recoverPoint_eq_some_iff rx (yFlag p ry) _).mpr ⟨ry, h, rfl, hry, rfl⟩

/-- Flipping the recovery flag recovers the negated point `-R = (rx, -ry)` (`main.tex:267`). -/
theorem recoverPoint_not_eq_neg {rx : ZMod p} {v : Bool} {R : params.curve.toAffine.Point}
    (hrec : params.recoverPoint rx v = some R) :
    params.recoverPoint rx (!v) = some (-R) := by
  obtain ⟨y, hns, rfl, hy, rfl⟩ := (params.recoverPoint_eq_some_iff rx v R).mp hrec
  rw [params.neg_some_eq, params.recoverPoint_eq_some_iff]
  exact ⟨-y, params.nonsingular_neg_y hns, rfl, neg_ne_zero.mpr hy,
    yFlag_neg_eq_not params.hp_odd hy⟩

/-! ### ECDSA with Key Recovery Algorithms (`main.tex:255-261`) -/

/-- `ECDSA.Sig.KeyGen`: given signing key `d ∈ ℤ_q`, produces
`(d, P = d G, addr = ℬ_{96..255}(H(P)))` (`main.tex:255`). -/
def ecdsaKeyGen (d : ZMod q) : ZMod q × params.curve.toAffine.Point × EthAddress :=
  let P := params.smul d params.basePoint
  (d, P, params.addrOf P)

/-- The address output of `ecdsaKeyGen d` is `params.addrOf (params.smul d params.basePoint)`. -/
@[simp] theorem ecdsaKeyGen_snd_snd (d : ZMod q) :
    (params.ecdsaKeyGen d).2.2 = params.addrOf (params.smul d params.basePoint) := by rfl

/-- `ECDSA.Sig.Sign`: deterministic signing with explicit nonce `r ∈ ℤ_q` (`main.tex:258`),
returning `none` if the ephemeral point `R = r G` is the point at infinity. -/
def ecdsaSign (d : ZMod q) (m : Msg) (r : ZMod q) : Option (ECDSASig p q) :=
  match params.smul r params.basePoint with
  | .zero => none
  | .some rx ry _ =>
    let s := (params.hashMsg m + d * xToScalar rx) / r
    some ⟨s, rx, yFlag p ry⟩

/-- `ECDSA.Sig.Recover`: key recovery formula `P = (s / R_x) • (R - (h / s) • G)` (`main.tex:261`).
Returns `none` if `s = 0`, `R_x ≡ 0 (mod q)`, or `(R_x, v)` recovers no valid affine point. -/
noncomputable def ecdsaRecover (σ : ECDSASig p q) (h : ZMod q) :
    Option params.curve.toAffine.Point :=
  let rxq : ZMod q := xToScalar σ.rx
  if σ.s = 0 ∨ rxq = 0 then
    none
  else
    match params.recoverPoint σ.rx σ.v with
    | none => none
    | some R =>
      some (params.smul (σ.s / rxq) (R - params.smul (h / σ.s) params.basePoint))

/-- `ECDSA.Sig.Verify`: recover `P` from `(σ, H(M))` and check `addr = ℬ_{96..255}(H(P))`
(`main.tex:261`). -/
noncomputable def ecdsaVerify (addr : EthAddress) (σ : ECDSASig p q) (m : Msg) : Bool :=
  match params.ecdsaRecover σ (params.hashMsg m) with
  | none => false
  | some P => decide (addr = params.addrOf P)

/-- Semantic characterization of `ecdsaVerify = true`. -/
theorem ecdsaVerify_eq_true_iff (addr : EthAddress) (σ : ECDSASig p q) (m : Msg) :
    params.ecdsaVerify addr σ m = true ↔
      ∃ P, params.ecdsaRecover σ (params.hashMsg m) = some P ∧ addr = params.addrOf P := by
  unfold ecdsaVerify
  cases h : params.ecdsaRecover σ (params.hashMsg m) with
  | none => simp
  | some P => simp

/-- Semantic characterization of `ecdsaRecover = some P`. -/
theorem ecdsaRecover_eq_some_iff (σ : ECDSASig p q) (h : ZMod q)
    (P : params.curve.toAffine.Point) :
    params.ecdsaRecover σ h = some P ↔
      σ.s ≠ 0 ∧ xToScalar (q := q) σ.rx ≠ 0 ∧
        ∃ R, params.recoverPoint σ.rx σ.v = some R ∧
          P = params.smul (σ.s / xToScalar σ.rx)
            (R - params.smul (h / σ.s) params.basePoint) := by
  unfold ecdsaRecover
  by_cases hcond : σ.s = 0 ∨ xToScalar (q := q) σ.rx = 0
  · simp only [hcond, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hs hrx
    exact absurd hcond (not_or.mpr ⟨hs, hrx⟩)
  · push Not at hcond
    simp only [hcond, or_self, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    cases hrec : params.recoverPoint σ.rx σ.v with
    | none => simp
    | some R =>
      simp only [Option.some.injEq, exists_eq_left']
      exact eq_comm

/-! ### Verification Equation, Key-Recovery Correctness, and Malleability (`main.tex:265-270`) -/

/-- Original ECDSA verification equation (`main.tex:265`):
`(h / s) • G + (R_x / s) • P = R` when `P = d • G`, `R = r • G`, and `s = (h + d R_x) / r`. -/
theorem ecdsa_verification_eq (d r h rxq : ZMod q) (hr : r ≠ 0)
    (hs : (h + d * rxq) / r ≠ 0) :
    let P := params.smul d params.basePoint
    let R := params.smul r params.basePoint
    let s := (h + d * rxq) / r
    params.smul (h / s) params.basePoint + params.smul (rxq / s) P = R := by
  intro P R s
  have hs_ne : s ≠ 0 := hs
  have hcomb : h / s + rxq / s * d = r := by
    have hsr : s * r = h + d * rxq := div_mul_cancel₀ _ hr
    field_simp [hs_ne]
    linear_combination -hsr
  calc
    params.smul (h / s) params.basePoint + params.smul (rxq / s) P
        = params.smul (h / s) params.basePoint +
          params.smul (rxq / s * d) params.basePoint := by
          rw [← params.mul_smul]
    _ = params.smul (h / s + rxq / s * d) params.basePoint := (params.add_smul _ _ _).symm
    _ = R := by rw [hcomb]

/-- ECDSA key-recovery algebraic identity (`main.tex:265`):
from `(h / s) • G + (R_x / s) • P = R`, we obtain `P = (s / R_x) • (R - (h / s) • G)`. -/
theorem ecdsa_key_recovery_of_verification_eq {P R : params.curve.toAffine.Point}
    {s h rxq : ZMod q} (hs : s ≠ 0) (hrxq : rxq ≠ 0)
    (hver : params.smul (h / s) params.basePoint + params.smul (rxq / s) P = R) :
    params.smul (s / rxq) (R - params.smul (h / s) params.basePoint) = P := by
  have hsub : R - params.smul (h / s) params.basePoint = params.smul (rxq / s) P := by
    rw [← hver, add_sub_cancel_left]
  rw [hsub, ← params.mul_smul]
  have hmul : s / rxq * (rxq / s) = 1 := by field_simp [hs, hrxq]
  rw [hmul, params.one_smul]

/-- Direct ECDSA key-recovery identity from signing key `d` and nonce `r` (`main.tex:265`). -/
theorem ecdsa_key_recovery_eq (d r h rxq : ZMod q) (hr : r ≠ 0) (hrxq : rxq ≠ 0)
    (hs : (h + d * rxq) / r ≠ 0) :
    let P := params.smul d params.basePoint
    let R := params.smul r params.basePoint
    let s := (h + d * rxq) / r
    params.smul (s / rxq) (R - params.smul (h / s) params.basePoint) = P :=
  params.ecdsa_key_recovery_of_verification_eq hs hrxq
    (params.ecdsa_verification_eq d r h rxq hr hs)

/-- If `r • G` is an affine point `(rx, ry)`, then `r ≠ 0` in `ℤ_q`. -/
theorem smul_ne_zero_of_eq_some {r : ZMod q} {rx ry : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    (hR_eq : params.smul r params.basePoint = WeierstrassCurve.Affine.Point.some rx ry hR) :
    r ≠ 0 := by
  intro hr
  rw [hr, params.zero_smul] at hR_eq
  cases hR_eq

/-- If `r • G = (rx, ry)` on the odd-prime-order short Weierstrass curve `E`, then `ry ≠ 0`. -/
theorem y_ne_zero_of_smul_eq_some {r : ZMod q} {rx ry : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    (hR_eq : params.smul r params.basePoint = WeierstrassCurve.Affine.Point.some rx ry hR) :
    ry ≠ 0 := by
  intro hry
  have hr : r ≠ 0 := params.smul_ne_zero_of_eq_some hR_eq
  have hneg_pt : -WeierstrassCurve.Affine.Point.some rx ry hR =
      WeierstrassCurve.Affine.Point.some rx ry hR := by
    rw [params.neg_some_eq hR]
    congr 1
    simp [hry]
  have hsmul_neg : params.smul (-r) params.basePoint = params.smul r params.basePoint := by
    rw [params.neg_smul, hR_eq, hneg_pt]
  have hr_neg : -r = r := params.smul_basePoint_injective hsmul_neg
  have h2r : (2 : ZMod q) * r = 0 := by linear_combination -hr_neg
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact absurd params.hq_odd (by omega)
  rcases mul_eq_zero.mp h2r with h2 | hr0
  · exact h2_ne h2
  · exact hr hr0

/-- Key-recovery correctness of `ecdsaSign`: an honestly generated signature recovers the exact
verification key `P = d • G`. -/
theorem ecdsaRecover_sign {d r : ZMod q} {m : Msg} {rx ry : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    (hR_eq : params.smul r params.basePoint = WeierstrassCurve.Affine.Point.some rx ry hR)
    (hrxq : xToScalar (q := q) rx ≠ 0)
    (hs : (params.hashMsg m + d * xToScalar rx) / r ≠ 0) :
    ∃ σ, params.ecdsaSign d m r = some σ ∧
      params.ecdsaRecover σ (params.hashMsg m) = some (params.smul d params.basePoint) := by
  have hr : r ≠ 0 := params.smul_ne_zero_of_eq_some hR_eq
  have hry : ry ≠ 0 := params.y_ne_zero_of_smul_eq_some hR_eq
  refine ⟨⟨(params.hashMsg m + d * xToScalar rx) / r, rx, yFlag p ry⟩, ?_, ?_⟩
  · simp [ecdsaSign, hR_eq]
  · rw [params.ecdsaRecover_eq_some_iff]
    refine ⟨hs, hrxq, WeierstrassCurve.Affine.Point.some rx ry hR,
      params.recoverPoint_some hR hry, ?_⟩
    rw [← hR_eq]
    exact (params.ecdsa_key_recovery_eq d r (params.hashMsg m) (xToScalar rx) hr hrxq hs).symm

/-- Full correctness of ECDSA with key recovery (`main.tex:255-265`): `ECDSA.Sig.Verify` accepts
every valid signature generated by `ECDSA.Sig.Sign` under the corresponding address. -/
theorem ecdsaVerify_sign {d r : ZMod q} {m : Msg} {rx ry : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    (hR_eq : params.smul r params.basePoint = WeierstrassCurve.Affine.Point.some rx ry hR)
    (hrxq : xToScalar (q := q) rx ≠ 0)
    (hs : (params.hashMsg m + d * xToScalar rx) / r ≠ 0) :
    ∃ σ, params.ecdsaSign d m r = some σ ∧
      params.ecdsaVerify (params.ecdsaKeyGen d).2.2 σ m = true := by
  obtain ⟨σ, hsign, hrec⟩ := params.ecdsaRecover_sign hR_eq hrxq hs
  refine ⟨σ, hsign, (params.ecdsaVerify_eq_true_iff _ _ _).mpr ?_⟩
  exact ⟨params.smul d params.basePoint, hrec, rfl⟩

/-- Negation symmetry of the original ECDSA verification equation (`main.tex:268`):
if `(h / s) • G + (R_x / s) • P = R`, then `(h / (-s)) • G + (R_x / (-s)) • P = -R`. -/
theorem ecdsa_verification_eq_neg {P R : params.curve.toAffine.Point} {s h rxq : ZMod q}
    (hver : params.smul (h / s) params.basePoint + params.smul (rxq / s) P = R) :
    params.smul (h / (-s)) params.basePoint + params.smul (rxq / (-s)) P = -R := by
  rw [div_neg, div_neg, params.neg_smul, params.neg_smul, ← neg_add, hver]

/-- Signature malleability of key recovery (`main.tex:267`): negating `(s, R_x, v)` to
`(-s, R_x, !v)` recovers the exact same public key `P`. -/
theorem ecdsa_malleability_recover {σ : ECDSASig p q} {h : ZMod q}
    {P : params.curve.toAffine.Point}
    (hrec : params.ecdsaRecover σ h = some P) :
    params.ecdsaRecover σ.negate h = some P := by
  obtain ⟨hs, hrxq, R, hpt, rfl⟩ := (params.ecdsaRecover_eq_some_iff σ h P).mp hrec
  rw [params.ecdsaRecover_eq_some_iff]
  refine ⟨neg_ne_zero.mpr hs, hrxq, -R, params.recoverPoint_not_eq_neg hpt, ?_⟩
  simp only [ECDSASig.negate_s, ECDSASig.negate_rx, neg_div, div_neg]
  rw [params.neg_smul, params.neg_smul, sub_neg_eq_add, neg_add_eq_sub, ← params.smul_neg, neg_sub]

/-- Signature malleability of `ECDSA.Sig.Verify` (`main.tex:267`): `(-s, R_x, !v)` passes
verification if and only if `(s, R_x, v)` does. -/
theorem ecdsa_malleability_verify (addr : EthAddress) (σ : ECDSASig p q) (m : Msg) :
    params.ecdsaVerify addr σ.negate m = params.ecdsaVerify addr σ m := by
  apply Bool.eq_iff_iff.mpr
  simp only [params.ecdsaVerify_eq_true_iff]
  refine ⟨fun ⟨P, hrec, haddr⟩ => ⟨P, ?_, haddr⟩, fun ⟨P, hrec, haddr⟩ => ⟨P, ?_, haddr⟩⟩
  · simpa using params.ecdsa_malleability_recover hrec
  · exact params.ecdsa_malleability_recover hrec

/-! ### Probabilistic `Cslib.Crypto.Signature.Scheme` Instantiation (`main.tex:255-261`) -/

/-- Uniform scalar sampling `r ←$ ℤ_q` in `Cslib.ProbComp` (`main.tex:250, 255, 258`). -/
def sampleScalar : Cslib.ProbComp (ZMod q) :=
  (fun i : Fin (q - 1 + 1) => (i.val : ZMod q)) <$> Cslib.ProbComp.unifFin (q - 1)

/-- Every scalar `x ∈ ℤ_q` lies in the support of `sampleScalar`. -/
theorem mem_support_sampleScalar (x : ZMod q) :
    x ∈ (Cslib.ProbComp.eval (sampleScalar (q := q))).support := by
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  have hlt : x.val < q - 1 + 1 := by
    have := x.val_lt
    omega
  rw [sampleScalar, Cslib.ProbComp.eval_map, Cslib.ProbComp.eval_unifFin,
    PMF.mem_support_map_iff]
  refine ⟨⟨x.val, hlt⟩, ?_, ZMod.natCast_zmod_val x⟩
  rw [PMF.mem_support_iff, Cslib.Probability.PMF.uniformOfFintype_apply]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

/-- Probabilistic `ECDSA.Sig.KeyGen`: sample `d ←$ ℤ_q` and output `(addrOf (d • G), d)`
(`main.tex:255`). -/
def ecdsaKeyGenProb : Cslib.ProbComp (EthAddress × ZMod q) :=
  (fun d => (params.addrOf (params.smul d params.basePoint), d)) <$> sampleScalar (q := q)

/-- Probabilistic `ECDSA.Sig.KeyGen` returning the elliptic curve verification key `P = d • G`
together with `d` (`main.tex:255`). -/
def ecdsaPointKeyGenProb : Cslib.ProbComp (params.curve.toAffine.Point × ZMod q) :=
  (fun d => (params.smul d params.basePoint, d)) <$> sampleScalar (q := q)

/-- Probabilistic `ECDSA.Sig.Sign`: sample `r ←$ ℤ_q` and compute `ecdsaSign d m r`
(`main.tex:258`). -/
def ecdsaSignProb (d : ZMod q) (m : Msg) : Cslib.ProbComp (Option (ECDSASig p q)) :=
  (fun r => params.ecdsaSign d m r) <$> sampleScalar (q := q)

/-- Verification predicate for `Option (ECDSASig p q)` under Ethereum address `addr`. -/
noncomputable def ecdsaVerifyOpt (addr : EthAddress) (m : Msg)
    (σ? : Option (ECDSASig p q)) : Bool :=
  match σ? with
  | none => false
  | some σ => params.ecdsaVerify addr σ m

/-- Verification predicate for `Option (ECDSASig p q)` checking recovery of exact curve point `P`.
-/
noncomputable def ecdsaPointVerifyOpt (P : params.curve.toAffine.Point) (m : Msg)
    (σ? : Option (ECDSASig p q)) : Bool :=
  match σ? with
  | none => false
  | some σ => decide (params.ecdsaRecover σ (params.hashMsg m) = some P)

/-- Ethereum ECDSA with verification key recovery packaged as a `Cslib.Crypto.Signature.Scheme`
(`main.tex:255-261`). -/
noncomputable def ecdsaSigScheme :
    Cslib.Crypto.Signature.Scheme EthAddress (ZMod q) Msg (Option (ECDSASig p q)) where
  keyGen := params.ecdsaKeyGenProb
  sign := params.ecdsaSignProb
  verify := params.ecdsaVerifyOpt

/-- Point-key ECDSA with key recovery packaged as a `Cslib.Crypto.Signature.Scheme`
(`main.tex:255-261`, outputting `sigvk = P`). -/
noncomputable def ecdsaPointSigScheme :
    Cslib.Crypto.Signature.Scheme params.curve.toAffine.Point (ZMod q) Msg
      (Option (ECDSASig p q)) where
  keyGen := params.ecdsaPointKeyGenProb
  sign := params.ecdsaSignProb
  verify := params.ecdsaPointVerifyOpt

/-- Support characterization of `ecdsaKeyGenProb`. -/
theorem mem_support_ecdsaKeyGenProb_iff (addr : EthAddress) (d : ZMod q) :
    (addr, d) ∈ (Cslib.ProbComp.eval params.ecdsaKeyGenProb).support ↔
      addr = params.addrOf (params.smul d params.basePoint) := by
  simp only [ecdsaKeyGenProb, Cslib.ProbComp.eval_map, PMF.mem_support_map_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨d', _, haddr, rfl⟩
    exact haddr.symm
  · intro haddr
    exact ⟨d, mem_support_sampleScalar d, haddr.symm, rfl⟩

/-- Semantic characterization of `ecdsaSigScheme.verify` on `some σ`. -/
@[simp] theorem ecdsaSigScheme_verify_some (addr : EthAddress) (m : Msg) (σ : ECDSASig p q) :
    params.ecdsaSigScheme.verify addr m (some σ) = params.ecdsaVerify addr σ m := by
  simp [ecdsaSigScheme, ecdsaVerifyOpt]

/-- Semantic characterization of `ecdsaPointSigScheme.verify` on `some σ`. -/
@[simp] theorem ecdsaPointSigScheme_verify_some (P : params.curve.toAffine.Point) (m : Msg)
    (σ : ECDSASig p q) :
    params.ecdsaPointSigScheme.verify P m (some σ) = true ↔
      params.ecdsaRecover σ (params.hashMsg m) = some P := by
  simp [ecdsaPointSigScheme, ecdsaPointVerifyOpt]

/-- If `ecdsaPointSigScheme` verifies a signature under point `P`, then `ecdsaSigScheme` verifies it
under `addrOf P`. -/
theorem ecdsaSigScheme_verify_of_pointVerify {P : params.curve.toAffine.Point} {m : Msg}
    {σ? : Option (ECDSASig p q)}
    (h : params.ecdsaPointSigScheme.verify P m σ? = true) :
    params.ecdsaSigScheme.verify (params.addrOf P) m σ? = true := by
  cases σ? with
  | none => simp [ecdsaPointSigScheme, ecdsaPointVerifyOpt] at h
  | some σ =>
    simp only [ecdsaPointSigScheme, ecdsaPointVerifyOpt, decide_eq_true_eq] at h
    exact (params.ecdsaVerify_eq_true_iff (params.addrOf P) σ m).mpr ⟨P, h, rfl⟩

/-- Support and non-degenerate correctness of `ecdsaSigScheme`: for every keypair `(addr, d)` in the
support of `ecdsaSigScheme.keyGen`, any non-degenerate nonce `r` produces a signature in the support
of `ecdsaSigScheme.sign d m` that passes verification. -/
theorem ecdsaSigScheme_verify_of_nondegen {addr : EthAddress} {d : ZMod q}
    (hkey : (addr, d) ∈ (Cslib.ProbComp.eval params.ecdsaSigScheme.keyGen).support)
    {m : Msg} {r : ZMod q} {rx ry : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    (hR_eq : params.smul r params.basePoint = WeierstrassCurve.Affine.Point.some rx ry hR)
    (hrxq : xToScalar (q := q) rx ≠ 0)
    (hs : (params.hashMsg m + d * xToScalar rx) / r ≠ 0) :
    ∃ σ, some σ ∈ (Cslib.ProbComp.eval (params.ecdsaSigScheme.sign d m)).support ∧
      params.ecdsaSigScheme.verify addr m (some σ) = true := by
  simp only [ecdsaSigScheme, ecdsaKeyGenProb, Cslib.ProbComp.eval_map,
    PMF.mem_support_map_iff] at hkey
  obtain ⟨d', _, hd'⟩ := hkey
  injection hd' with haddr hd_eq
  subst hd_eq
  obtain ⟨σ, hsign, hver⟩ := params.ecdsaVerify_sign hR_eq hrxq hs
  refine ⟨σ, ?_, ?_⟩
  · simp only [ecdsaSigScheme, ecdsaSignProb, Cslib.ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨r, mem_support_sampleScalar r, hsign⟩
  · simpa [ecdsaSigScheme, ecdsaVerifyOpt, ← haddr, ecdsaKeyGen] using hver

/-- Support and non-degenerate correctness of `ecdsaPointSigScheme`. -/
theorem ecdsaPointSigScheme_verify_of_nondegen {P : params.curve.toAffine.Point} {d : ZMod q}
    (hkey : (P, d) ∈ (Cslib.ProbComp.eval params.ecdsaPointSigScheme.keyGen).support)
    {m : Msg} {r : ZMod q} {rx ry : ZMod p}
    {hR : params.curve.toAffine.Nonsingular rx ry}
    (hR_eq : params.smul r params.basePoint = WeierstrassCurve.Affine.Point.some rx ry hR)
    (hrxq : xToScalar (q := q) rx ≠ 0)
    (hs : (params.hashMsg m + d * xToScalar rx) / r ≠ 0) :
    ∃ σ, some σ ∈ (Cslib.ProbComp.eval (params.ecdsaPointSigScheme.sign d m)).support ∧
      params.ecdsaPointSigScheme.verify P m (some σ) = true := by
  simp only [ecdsaPointSigScheme, ecdsaPointKeyGenProb, Cslib.ProbComp.eval_map,
    PMF.mem_support_map_iff] at hkey
  obtain ⟨d', _, hd'⟩ := hkey
  injection hd' with hP hd_eq
  subst hd_eq
  obtain ⟨σ, hsign, hrec⟩ := params.ecdsaRecover_sign hR_eq hrxq hs
  refine ⟨σ, ?_, ?_⟩
  · simp only [ecdsaPointSigScheme, ecdsaSignProb, Cslib.ProbComp.eval_map,
      PMF.mem_support_map_iff]
    exact ⟨r, mem_support_sampleScalar r, hsign⟩
  · simp [ecdsaPointSigScheme, ecdsaPointVerifyOpt, ← hP, hrec]

end ECDSAParams

end Papers.arxiv_2507_12670
