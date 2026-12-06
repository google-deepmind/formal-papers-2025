module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Buniechukwu Njoku, Sonai Biswas, Milad
   Ghadimi, Mohammad Shojafar, Gabriele Gradoni, Riccardo Bassoli, Frank H. P. Fitzek, "Quantum
   Enhanced Entropy Pool for Cryptographic Applications and Proofs", arXiv:2506.14340,
   https://arxiv.org/abs/2506.14340. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Core Definitions for Quantum-Enhanced Entropy Pool VRFs (`arXiv:2506.14340`)

This module defines the cryptographic primitives and security properties appearing in the compiled
sections of Njoku et al., *"Quantum Enhanced Entropy Pool for Cryptographic Applications and
Proofs"* (`arXiv:2506.14340`), Sections 2 and 3.1 (`main.tex`, lines 143–229):

* Section 2 (`main.tex:143`): VRF security properties **Domain-Range Correctness** and
  **Unique Provability**, formulated asymptotically with `Cslib.Crypto.Negligible`.
* Section 3.1 (`main.tex:157-177`, Eqs. 1–3): the **Ed25519** signature scheme over a group
  of prime order `q` (written additively as a `ZMod q`-module).
* Section 3.1 (`main.tex:181-229`, Eqs. 4–11): the **Elliptic Curve Verifiable Random Function
  (ECVRF)** over a multiplicative cyclic group `G` of prime order `q`, together with the
  modular exponentiation operation `ecvrfPow` matching `B ^ x`, `P ^ x`, `B ^ r`, `P ^ r`,
  `B ^ s X ^ (-c)`, and `P ^ s Z ^ (-c)`.

## Main definitions

* `Papers.arxiv_2506_14340.VRFFamily`: security-parameterized Verifiable Random Function family.
* `Papers.arxiv_2506_14340.VRFFamily.DomainRangeCorrect`: Domain-Range Correctness
  (`main.tex:143`).
* `Papers.arxiv_2506_14340.VRFFamily.UniqueProvability`: Unique Provability (`main.tex:143`).
* `Papers.arxiv_2506_14340.Ed25519Signature`, `ed25519PublicKey`, `ed25519Sign`, `ed25519Verify`:
  Ed25519 key generation, signing, and verification (Eqs. 1–3, `main.tex:161-175`).
* `Papers.arxiv_2506_14340.ecvrfPow`, `ECVRFProof`, `ecvrfPublicKey`, `ecvrfEval`, `ecvrfProve`,
  `ecvrfRecomputeRB`, `ecvrfRecomputeRP`, `ecvrfVerifyCommitments`, `ecvrfVerify`:
  ECVRF key generation, hash-to-curve evaluation, proof construction, and verification
  (Eqs. 4–11, `main.tex:185-227`).
-/

public section

namespace Papers.arxiv_2506_14340

open Cslib.Crypto
open scoped NNReal ENNReal

/-! ### Section 2: VRF Family and Core Security Properties (`main.tex:143`) -/

/-- A security-parameterized Verifiable Random Function (VRF) family, capturing probabilistic
key generation, keyed evaluation `F_{sk}(x)`, target range set `R`, and probabilistic
verification `Verify(pk, x, v, π)` referenced in Section 2 (`main.tex:143`). -/
structure VRFFamily where
  /-- Public key space at security parameter `n`. -/
  PK : ℕ → Type*
  /-- Secret key space at security parameter `n`. -/
  SK : ℕ → Type*
  /-- Input domain `D` at security parameter `n`. -/
  Domain : ℕ → Type*
  /-- Ambient output space containing the range `R` at security parameter `n`. -/
  Range : ℕ → Type*
  /-- Proof space at security parameter `n`. -/
  Proof : ℕ → Type*
  /-- Valid range subset `R_n ⊆ Range n` at security parameter `n`. -/
  validRange : (n : ℕ) → Set (Range n)
  /-- Key-pair generator producing `(pk, sk)` at security parameter `n`. -/
  keyGen : (n : ℕ) → PMF (PK n × SK n)
  /-- Keyed function evaluation `F_{sk}(x)` at security parameter `n`. -/
  eval : (n : ℕ) → SK n → Domain n → Range n
  /-- Probabilistic verification algorithm returning `true` (`YES`) or `false`. -/
  verify : (n : ℕ) → PK n → Domain n → Range n → Proof n → PMF Bool

/-- **Domain-Range Correctness** (Section 2, `main.tex:143`): for every family of inputs
`x n ∈ D_n`, the output `F_{sk}(x n)` falls outside the valid range `R_n` with negligible
probability over `(pk, sk) ← keyGen n` (equivalently, lies in `R_n` with overwhelming
probability). -/
def VRFFamily.DomainRangeCorrect (V : VRFFamily) : Prop :=
  ∀ x : (n : ℕ) → V.Domain n,
    Negligible fun n =>
      ((V.keyGen n).toOuterMeasure {k | V.eval n k.2 (x n) ∉ V.validRange n}).toNNReal

/-- **Unique Provability** (Section 2, `main.tex:143`): for every family of public keys `pk`,
inputs `x`, distinct candidate values `v₁ ≠ v₂`, and candidate proofs `π₁, π₂`, the probability
that independent verifications of `(pk, x, v₁, π₁)` and `(pk, x, v₂, π₂)` both return `YES`
(`true`) is negligible. -/
def VRFFamily.UniqueProvability (V : VRFFamily) : Prop :=
  ∀ (pk : (n : ℕ) → V.PK n) (x : (n : ℕ) → V.Domain n)
    (v₁ v₂ : (n : ℕ) → V.Range n), (∀ n, v₁ n ≠ v₂ n) →
    ∀ (π₁ π₂ : (n : ℕ) → V.Proof n),
      Negligible fun n =>
        (((V.verify n (pk n) (x n) (v₁ n) (π₁ n)) true) *
          ((V.verify n (pk n) (x n) (v₂ n) (π₂ n)) true)).toNNReal

/-- Unfolding lemma for `VRFFamily.DomainRangeCorrect`. -/
theorem VRFFamily.domainRangeCorrect_iff (V : VRFFamily) :
    V.DomainRangeCorrect ↔
      ∀ x : (n : ℕ) → V.Domain n,
        Negligible fun n =>
          ((V.keyGen n).toOuterMeasure {k | V.eval n k.2 (x n) ∉ V.validRange n}).toNNReal :=
  Iff.rfl

/-- Unfolding lemma for `VRFFamily.UniqueProvability`. -/
theorem VRFFamily.uniqueProvability_iff (V : VRFFamily) :
    V.UniqueProvability ↔
      ∀ (pk : (n : ℕ) → V.PK n) (x : (n : ℕ) → V.Domain n)
        (v₁ v₂ : (n : ℕ) → V.Range n), (∀ n, v₁ n ≠ v₂ n) →
        ∀ (π₁ π₂ : (n : ℕ) → V.Proof n),
          Negligible fun n =>
            (((V.verify n (pk n) (x n) (v₁ n) (π₁ n)) true) *
              ((V.verify n (pk n) (x n) (v₂ n) (π₂ n)) true)).toNNReal :=
  Iff.rfl

/-- If `eval` always lands in `validRange`, the VRF family satisfies Domain-Range Correctness with
zero error probability. -/
theorem VRFFamily.domainRangeCorrect_of_forall (V : VRFFamily)
    (h : ∀ n sk x, V.eval n sk x ∈ V.validRange n) : V.DomainRangeCorrect := by
  intro x
  have hzero : (fun n => ((V.keyGen n).toOuterMeasure
      {k | V.eval n k.2 (x n) ∉ V.validRange n}).toNNReal) = fun _ => 0 := by
    funext n
    have hemp : {k : V.PK n × V.SK n | V.eval n k.2 (x n) ∉ V.validRange n} = ∅ := by
      ext k
      simp [h n k.2 (x n)]
    simp [hemp]
  rw [hzero]
  exact negligible_zero

/-! ### Section 3.1: Ed25519 Signature Scheme (`main.tex:157-177`, Eqs. 1–3) -/

/-- An Ed25519 signature pair `σ = (R, S)` with curve-point commitment `R` and scalar response
`S ∈ ZMod q` (Section 3.1, Eq. 2, `main.tex:167-169`). -/
@[ext]
structure Ed25519Signature (G : Type*) (q : ℕ) where
  /-- Commitment point `R = r · B`. -/
  commitment : G
  /-- Response scalar `S = r + H(R, pk, m) · s (mod q)`. -/
  response : ZMod q
  deriving DecidableEq

section Ed25519Defs

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Ed25519 Key Generation** (Section 3.1, Eq. 1, `main.tex:161`): given base point `B ∈ G` and
private scalar `s ∈ ZMod q`, computes `pk = s · B`. -/
def ed25519PublicKey (B : G) (s : ZMod q) : G :=
  s • B

/-- **Ed25519 Signing** (Section 3.1, Eq. 2, `main.tex:169`): given base point `B`, hash function
`H`, private scalar `s`, nonce scalar `r`, and message `m`, produces
`R = r · B` and `S = r + H(R, s · B, m) · s (mod q)`. -/
@[expose, simps]
def ed25519Sign (B : G) (H : G → G → M → ZMod q) (s r : ZMod q) (m : M) :
    Ed25519Signature G q where
  commitment := r • B
  response := r + H (r • B) (ed25519PublicKey B s) m * s

/-- **Ed25519 Verification** (Section 3.1, Eq. 3, `main.tex:175`): accepts signature `σ = (R, S)`
on message `m` under public key `pk` iff `S · B = R + H(R, pk, m) · pk`. -/
def ed25519Verify (B : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (σ : Ed25519Signature G q) : Prop :=
  σ.response • B = σ.commitment + H σ.commitment pk m • pk

/-- Semantic equation for `ed25519PublicKey`: `pk = s · B`. -/
theorem ed25519PublicKey_smul (B : G) (s : ZMod q) :
    ed25519PublicKey B s = s • B := by rfl

/-- Characterization of the Ed25519 verification equation (Eq. 3, `main.tex:175`). -/
theorem ed25519Verify_iff (B : G) (H : G → G → M → ZMod q) (pk : G) (m : M)
    (σ : Ed25519Signature G q) :
    ed25519Verify B H pk m σ ↔
      σ.response • B = σ.commitment + H σ.commitment pk m • pk := Iff.rfl

end Ed25519Defs

/-! ### Section 3.1: Modular Group Exponentiation & ECVRF (`main.tex:181-229`, Eqs. 4–11) -/

section ModularPow

variable {q : ℕ} {G : Type*} [CommGroup G]

/-- Scalar exponentiation `g ^ x` of a multiplicative group element `g` by `x : ZMod q`,
implemented as `g ^ x.val`. When `G` has exponent `q` (in particular, prime order `q`), this
satisfies all laws of a `ZMod q`-exponentiation action. -/
def ecvrfPow (g : G) (x : ZMod q) : G :=
  g ^ x.val

/-- Exponentiation by `0 : ZMod q` yields the group identity `1`. -/
@[simp] theorem ecvrfPow_zero (g : G) : ecvrfPow g (0 : ZMod q) = 1 := by
  simp [ecvrfPow]

/-- Exponentiation of the identity `1 : G` yields `1`. -/
@[simp] theorem ecvrfPow_one_base (x : ZMod q) : ecvrfPow (1 : G) x = 1 := by
  simp [ecvrfPow]

/-- Exponentiation by `1 : ZMod q` is the identity map when `q` is prime. -/
@[simp] theorem ecvrfPow_one_exp [Fact q.Prime] (g : G) : ecvrfPow g (1 : ZMod q) = g := by
  have : Fact (1 < q) := ⟨(Fact.out : q.Prime).one_lt⟩
  simp [ecvrfPow, ZMod.val_one]

/-- Natural-number coercion into `ZMod q` agrees with ordinary group power when `g ^ q = 1`. -/
theorem ecvrfPow_natCast {g : G} (hg : g ^ q = 1) (k : ℕ) :
    ecvrfPow g (k : ZMod q) = g ^ k := by
  cases q with
  | zero =>
    simp [ecvrfPow]
  | succ m =>
    rw [ecvrfPow, ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod k (m + 1), pow_add, pow_mul, hg, one_pow, one_mul]

/-- Exponent addition law `g ^ (a + b) = g ^ a * g ^ b` when `g ^ q = 1`. -/
theorem ecvrfPow_add [NeZero q] {g : G} (hg : g ^ q = 1) (a b : ZMod q) :
    ecvrfPow g (a + b) = ecvrfPow g a * ecvrfPow g b := by
  have hcast : a + b = ((a.val + b.val : ℕ) : ZMod q) := by
    simp [Nat.cast_add]
  rw [hcast, ecvrfPow_natCast hg, pow_add, ecvrfPow, ecvrfPow]

/-- Exponent negation law `g ^ (-a) = (g ^ a)⁻¹` when `g ^ q = 1`. -/
theorem ecvrfPow_neg [NeZero q] {g : G} (hg : g ^ q = 1) (a : ZMod q) :
    ecvrfPow g (-a) = (ecvrfPow g a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ecvrfPow_add hg, neg_add_cancel, ecvrfPow_zero]

/-- Exponent subtraction law `g ^ (a - b) = g ^ a * (g ^ b)⁻¹` when `g ^ q = 1`. -/
theorem ecvrfPow_sub [NeZero q] {g : G} (hg : g ^ q = 1) (a b : ZMod q) :
    ecvrfPow g (a - b) = ecvrfPow g a * (ecvrfPow g b)⁻¹ := by
  rw [sub_eq_add_neg, ecvrfPow_add hg, ecvrfPow_neg hg]

/-- Iterated exponentiation law `(g ^ a) ^ b = g ^ (a * b)` when `g ^ q = 1`. -/
theorem ecvrfPow_mul [NeZero q] {g : G} (hg : g ^ q = 1) (a b : ZMod q) :
    ecvrfPow (ecvrfPow g a) b = ecvrfPow g (a * b) := by
  have hcast : a * b = ((a.val * b.val : ℕ) : ZMod q) := by
    simp [Nat.cast_mul]
  rw [ecvrfPow, ecvrfPow, ← pow_mul, hcast, ecvrfPow_natCast hg]

/-- Exponentiation distributes over multiplication in a commutative group. -/
theorem ecvrfPow_mul_base (g h : G) (a : ZMod q) :
    ecvrfPow (g * h) a = ecvrfPow g a * ecvrfPow h a := by
  simp [ecvrfPow, mul_pow]

/-- Exponentiation commutes with group inversion. -/
theorem ecvrfPow_inv_base (g : G) (a : ZMod q) :
    ecvrfPow g⁻¹ a = (ecvrfPow g a)⁻¹ := by
  simp [ecvrfPow, inv_pow]

/-- In a group of prime exponent `q`, any non-identity element `g ≠ 1` with `g ^ q = 1` has
exact order `q`, making `x ↦ g ^ x` injective on `ZMod q`. -/
theorem ecvrfPow_injective [Fact q.Prime] {g : G} (hgq : g ^ q = 1) (hg1 : g ≠ 1) :
    Function.Injective (ecvrfPow g : ZMod q → G) := by
  have hprime : q.Prime := Fact.out
  have hord : orderOf g = q :=
    (hprime.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hgq)).resolve_left
      (by simpa [orderOf_eq_one_iff] using hg1)
  intro a b hab
  have hsub : g ^ (a - b).val = 1 := by
    change ecvrfPow g (a - b) = 1
    rw [ecvrfPow_sub hgq, hab, mul_inv_cancel]
  have hdvd : q ∣ (a - b).val := by
    have h := orderOf_dvd_of_pow_eq_one hsub
    rwa [hord] at h
  have hlt : (a - b).val < q := ZMod.val_lt (a - b)
  have hval0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp hval0)

/-- In a group of prime order `q`, `x ↦ B ^ x` is bijective whenever `B ≠ 1`. -/
theorem ecvrfPow_bijective [Fact q.Prime] [Fintype G] (hcard : Fintype.card G = q)
    {B : G} (hB : B ≠ 1) :
    Function.Bijective (ecvrfPow B : ZMod q → G) := by
  have hBq : B ^ q = 1 := hcard ▸ pow_card_eq_one (x := B)
  have hinj := ecvrfPow_injective hBq hB
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj, by rw [ZMod.card, hcard]⟩

end ModularPow

/-! ### Section 3.1: ECVRF Data Structures and Protocol Algorithms (`main.tex:181-229`) -/

/-- An ECVRF proof triple `π = (Z, c, s)` consisting of the VRF output point `Z ∈ G`,
challenge `c ∈ H`, and response scalar `s ∈ ZMod q` (Section 3.1, Eqs. 6–8, `main.tex:200`). -/
@[ext]
structure ECVRFProof (G H : Type*) (q : ℕ) where
  /-- VRF output group element `Z = P ^ x`. -/
  output : G
  /-- Fiat–Shamir challenge `c = H(P, Z, R_B, R_P)`. -/
  challenge : H
  /-- Schnorr/Chaum–Pedersen response `s = r + x · ι(c) ∈ ZMod q`. -/
  response : ZMod q
  deriving DecidableEq

section ECVRFDefs

variable {q : ℕ} {G H α : Type*} [CommGroup G]

/-- **ECVRF Key Generation** (Section 3.1, Eq. 4, `main.tex:183-185`): given generator `B ∈ G`
and nonzero secret key `x ∈ (ZMod q)ˣ` (matching `x ∈ Z_q \ {0}`), outputs public key
`X = B ^ x ∈ G`. -/
def ecvrfPublicKey (B : G) (x : (ZMod q)ˣ) : G :=
  ecvrfPow B (x : ZMod q)

/-- **ECVRF Output Evaluation** (Section 3.1, Eqs. 5–6, `main.tex:193, 198`): computes
`P = HTC(X, a)` and returns `Z = P ^ x ∈ G`. -/
def ecvrfEval (htc : G → α → G) (X : G) (x : (ZMod q)ˣ) (a : α) : G :=
  ecvrfPow (htc X a) (x : ZMod q)

/-- **ECVRF Proof Generation** (Section 3.1, Eqs. 5–8, `main.tex:191-213`): given generator `B`,
hash-to-curve map `htc`, challenge hash `hash : G → G → G → G → H`, challenge embedding
`ι : H ↪ ZMod q`, nonzero secret key `x ∈ (ZMod q)ˣ`, random nonce `r ∈ ZMod q`, and input `a`,
produces `π = (Z, c, s)` with `P = htc (B^x) a`, `Z = P^x`, `R_B = B^r`, `R_P = P^r`,
`c = hash P Z R_B R_P`, and `s = r + x · ι(c)`. -/
@[expose, simps]
def ecvrfProve (B : G) (htc : G → α → G) (hash : G → G → G → G → H) (ι : H ↪ ZMod q)
    (x : (ZMod q)ˣ) (r : ZMod q) (a : α) : ECVRFProof G H q :=
  let X := ecvrfPublicKey B x
  let P := htc X a
  let Z := ecvrfPow P (x : ZMod q)
  let RB := ecvrfPow B r
  let RP := ecvrfPow P r
  let c := hash P Z RB RP
  { output := Z
    challenge := c
    response := r + (x : ZMod q) * ι c }

/-- First recomputed verification commitment `R_B = B ^ s · X ^ (-ι(c))`
(Section 3.1, Eq. 10, `main.tex:223`). -/
def ecvrfRecomputeRB (B X : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) : G :=
  ecvrfPow B s * (ecvrfPow X (ι c))⁻¹

/-- Second recomputed verification commitment `R_P = P ^ s · Z ^ (-ι(c))`
(Section 3.1, Eq. 10, `main.tex:223`). -/
def ecvrfRecomputeRP (P Z : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) : G :=
  ecvrfPow P s * (ecvrfPow Z (ι c))⁻¹

/-- The Chaum–Pedersen commitment-recomputation relation underlying ECVRF verification
(Section 3.1, Eq. 10, `main.tex:223`): `B ^ s X ^ (-ι(c)) = R_B` and
`P ^ s Z ^ (-ι(c)) = R_P`. -/
@[expose]
def ecvrfVerifyCommitments (B P X Z RB RP : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) : Prop :=
  ecvrfRecomputeRB B X ι c s = RB ∧ ecvrfRecomputeRP P Z ι c s = RP

/-- Computable decidability of `ecvrfVerifyCommitments` when equality in `G` is decidable. -/
instance [DecidableEq G] (B P X Z RB RP : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) :
    Decidable (ecvrfVerifyCommitments B P X Z RB RP ι c s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **ECVRF Verification** (Section 3.1, Eqs. 9–11, `main.tex:217-229`): given public key `X`,
input `a`, and proof `π = (Z, c, s)`, recomputes `P = htc X a`, `R_B = B ^ s X ^ (-ι(c))`,
`R_P = P ^ s Z ^ (-ι(c))`, and accepts iff `c = hash P Z R_B R_P`. -/
def ecvrfVerify (B : G) (htc : G → α → G) (hash : G → G → G → G → H) (ι : H ↪ ZMod q)
    (X : G) (a : α) (π : ECVRFProof G H q) : Prop :=
  let P := htc X a
  let RB := ecvrfRecomputeRB B X ι π.challenge π.response
  let RP := ecvrfRecomputeRP P π.output ι π.challenge π.response
  π.challenge = hash P π.output RB RP

/-- Semantic equation for `ecvrfPublicKey` (Eq. 4). -/
theorem ecvrfPublicKey_eq_pow (B : G) (x : (ZMod q)ˣ) :
    ecvrfPublicKey B x = ecvrfPow B (x : ZMod q) := by rfl

/-- Semantic equation for `ecvrfEval` (Eqs. 5–6). -/
theorem ecvrfEval_eq_pow (htc : G → α → G) (X : G) (x : (ZMod q)ˣ) (a : α) :
    ecvrfEval htc X x a = ecvrfPow (htc X a) (x : ZMod q) := by rfl

/-- Semantic equation for `ecvrfRecomputeRB` (Eq. 10). -/
theorem ecvrfRecomputeRB_eq (B X : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) :
    ecvrfRecomputeRB B X ι c s = ecvrfPow B s * (ecvrfPow X (ι c))⁻¹ := by rfl

/-- Semantic equation for `ecvrfRecomputeRP` (Eq. 10). -/
theorem ecvrfRecomputeRP_eq (P Z : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) :
    ecvrfRecomputeRP P Z ι c s = ecvrfPow P s * (ecvrfPow Z (ι c))⁻¹ := by rfl

/-- Characterization of `ecvrfVerifyCommitments` (Eq. 10). -/
theorem ecvrfVerifyCommitments_iff (B P X Z RB RP : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) :
    ecvrfVerifyCommitments B P X Z RB RP ι c s ↔
      ecvrfRecomputeRB B X ι c s = RB ∧ ecvrfRecomputeRP P Z ι c s = RP := Iff.rfl

/-- Characterization of `ecvrfVerify` (Eqs. 9–11). -/
theorem ecvrfVerify_iff (B : G) (htc : G → α → G) (hash : G → G → G → G → H) (ι : H ↪ ZMod q)
    (X : G) (a : α) (π : ECVRFProof G H q) :
    ecvrfVerify B htc hash ι X a π ↔
      π.challenge = hash (htc X a) π.output
        (ecvrfRecomputeRB B X ι π.challenge π.response)
        (ecvrfRecomputeRP (htc X a) π.output ι π.challenge π.response) := Iff.rfl

end ECVRFDefs

/-- Parameters specifying a security-parameterized family of prime-order ECVRF instances
`(G n, B n, q n)` with hash-to-curve maps `htc n` and challenge spaces `H n` of size at least
`2 ^ n`. -/
structure ECVRFFamilyParams where
  /-- Prime group order `q n` at security parameter `n`. -/
  order : ℕ → ℕ
  /-- Every group order is prime. -/
  prime_order : ∀ n, (order n).Prime
  /-- Multiplicative group carrier `G n` at security parameter `n`. -/
  Group : ℕ → Type
  /-- Commutative group instance on `G n`. -/
  commGroup : ∀ n, CommGroup (Group n)
  /-- Decidable equality on `G n`. -/
  decidableEqGroup : ∀ n, DecidableEq (Group n)
  /-- Finiteness instance on `G n`. -/
  fintypeGroup : ∀ n, Fintype (Group n)
  /-- Cardinality equals `order n`. -/
  card_eq : ∀ n, @Fintype.card (Group n) (fintypeGroup n) = order n
  /-- Designated generator `B n ∈ G n`. -/
  generator : ∀ n, Group n
  /-- Generator is non-identity. -/
  generator_ne_one : ∀ n, generator n ≠ (commGroup n).one
  /-- Input domain type `D n`. -/
  Domain : ℕ → Type
  /-- Hash-to-curve function `HTC_n : G_n → D_n → G_n` (Eq. 5). -/
  htc : ∀ n, Group n → Domain n → Group n
  /-- Challenge set `H n` (Eq. 7). -/
  Challenge : ℕ → Type
  /-- Finiteness instance on `H n`. -/
  fintypeChallenge : ∀ n, Fintype (Challenge n)
  /-- Nonemptiness instance on `H n`. -/
  nonemptyChallenge : ∀ n, Nonempty (Challenge n)
  /-- Challenge embedding `ι_n : H_n ↪ ZMod (q n)` connecting Eq. (7) and Eq. (8). -/
  challengeEmb : ∀ n, Challenge n ↪ ZMod (order n)
  /-- Challenge space grows at least exponentially: `2 ^ n ≤ |H n|`. -/
  challenge_card_ge : ∀ n, 2 ^ n ≤ @Fintype.card (Challenge n) (fintypeChallenge n)

end Papers.arxiv_2506_14340
