module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Hamza, Mohammad EL Hindi, Seifeddine
   Kadri, Therrar Kadri, Yahya Awad, "Extending the ElGamal Cryptosystem to the Third Group of
   Units of $\Z_{n}$", arXiv:2504.15202 (v1), https://arxiv.org/abs/2504.15202v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.IteratedUnits.Basic

import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.Data.ZMod.Pow

/-!
# Classical and Second-Unit ElGamal Cryptosystems

This module formalizes the preliminary public-key cryptosystems reviewed in Section 2 of
Jana Hamza, Mohammad EL Hindi, Seifeddine Kadri, Therrar Kadri, and Yahya Awad, *"Extending
the ElGamal Cryptosystem to the Third Group of Units of $\mathbb{Z}_n$"* (`arXiv:2504.15202v1`):

1. **Classical ElGamal over `ZMod p` and `(ZMod p)ˣ`**: key generation, encryption, decryption,
   and decryption correctness for prime moduli `p` with private exponent `a ≤ p - 1`.
2. **Extended ElGamal over the second group of units `ZMod.SecondUnits hθ₁` (Case 1, where both
   `(ZMod n)ˣ` and `ZMod.SecondUnits hθ₁` are cyclic)**: generator construction from a primitive
   root unit `s : (ZMod n.totient)ˣ`, key generation, encryption, decryption via `ZMod.secondMul`,
   and decryption correctness for `a ≤ n.totient.totient`.
3. **Extended ElGamal over the second group of units for `n = 3 * p` (Case 2, where `(ZMod n)ˣ`
   is non-cyclic while the second-unit group is cyclic)**: non-cyclicity of `(ZMod (3 * p))ˣ` and
   `(ZMod (3 * p).totient)ˣ` for primes `p > 3`, cyclicity of the Chinese remainder product
   `(ZMod 2)ˣ × (ZMod (p - 1))ˣ`, the Chinese remainder generator `u2Case2CrtGenerator`, and key
   generation, encryption, decryption, and decryption correctness modulo `p`.

## Main declarations

* `ClassicalPublicKey`, `ClassicalCiphertext`, `classicalKeyGen`, `classicalEncrypt`,
  `classicalDecrypt`, `classical_elgamal_decrypt_eq`.
* `ClassicalUnitCiphertext`, `classicalUnitEncrypt`, `classicalUnitDecrypt`,
  `classical_unit_elgamal_decrypt_eq`.
* `u2GeneratorFromExponent`, `isPrimitiveRoot_u2GeneratorFromExponent`, `U2Case1PublicKey`,
  `U2Case1Ciphertext`, `u2Case1KeyGen`, `u2Case1Encrypt`, `u2Case1Decrypt`,
  `u2_case1_elgamal_decrypt_eq`.
* `not_isCyclic_units_three_mul_prime`, `not_isCyclic_units_totient_three_mul_prime`,
  `isCyclic_prod_units_three_mul_prime`, `isCyclic_units_totient_prime`,
  `u2Case2CrtGenerator`, `u2Case2CrtGenerator_cast_three`, `u2Case2CrtGenerator_cast_prime`,
  `U2Case2PublicKey`, `U2Case2Ciphertext`, `u2Case2KeyGen`, `u2Case2Encrypt`,
  `u2Case2Decrypt`, `u2_case2_elgamal_decrypt_eq`.

## Source correspondence

* `final_bs_paper.tex` (`arXiv:2504.15202v1`, Section 2):
  - Classical ElGamal Key Generation, Encryption, and Decryption: `ClassicalPublicKey`,
    `ClassicalCiphertext`, `classicalKeyGen`, `classicalEncrypt`, `classicalDecrypt`,
    `classical_elgamal_decrypt_eq`, `ClassicalUnitCiphertext`, `classicalUnitEncrypt`,
    `classicalUnitDecrypt`, `classical_unit_elgamal_decrypt_eq`.
  - Extended ElGamal over the second group of units, Case 1: `u2GeneratorFromExponent`,
    `isPrimitiveRoot_u2GeneratorFromExponent`, `U2Case1PublicKey`, `U2Case1Ciphertext`,
    `u2Case1KeyGen`, `u2Case1Encrypt`, `u2Case1Decrypt`, `u2_case1_elgamal_decrypt_eq`.
  - Extended ElGamal over the second group of units, Case 2 (`n = 3 * p`):
    `not_isCyclic_units_three_mul_prime`, `not_isCyclic_units_totient_three_mul_prime`,
    `isCyclic_prod_units_three_mul_prime`, `isCyclic_units_totient_prime`,
    `u2Case2CrtGenerator`, `u2Case2CrtGenerator_cast_three`, `u2Case2CrtGenerator_cast_prime`,
    `U2Case2PublicKey`, `U2Case2Ciphertext`, `u2Case2KeyGen`, `u2Case2Encrypt`,
    `u2Case2Decrypt`, `u2_case2_elgamal_decrypt_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_15202

open PaperLib

/-! ### 1. Classical ElGamal over `ZMod p` and `(ZMod p)ˣ` -/

/-- Public key `(α, α ^ a)` for the classical ElGamal cryptosystem over `(ZMod p)ˣ`. -/
@[ext]
structure ClassicalPublicKey (p : ℕ) where
  /-- Public generator `α` of `(ZMod p)ˣ`. -/
  generator : (ZMod p)ˣ
  /-- Public key element `α ^ a` in `(ZMod p)ˣ`. -/
  publicElement : (ZMod p)ˣ

/-- Ciphertext `(γ, δ)` in `ZMod p × ZMod p` for classical ElGamal encryption. -/
@[ext]
structure ClassicalCiphertext (p : ℕ) where
  /-- Ephemeral element `γ = α ^ k` in `ZMod p`. -/
  ephemeral : ZMod p
  /-- Masked message `δ = m * (α ^ a) ^ k` in `ZMod p`. -/
  maskedMessage : ZMod p

/-- Classical ElGamal key generation producing `(α, α ^ a)` from generator `α` and private
exponent `a`. -/
def classicalKeyGen (p : ℕ) (α : (ZMod p)ˣ) (a : ℕ) : ClassicalPublicKey p :=
  ⟨α, α ^ a⟩

/-- Classical ElGamal encryption of `m : ZMod p` under public key `pk` with ephemeral exponent
`k`. -/
def classicalEncrypt {p : ℕ} (pk : ClassicalPublicKey p) (m : ZMod p) (k : ℕ) :
    ClassicalCiphertext p :=
  ⟨(pk.generator : ZMod p) ^ k, m * (pk.publicElement : ZMod p) ^ k⟩

/-- Classical ElGamal decryption of ciphertext `c` using private exponent `a`. -/
def classicalDecrypt {p : ℕ} (a : ℕ) (c : ClassicalCiphertext p) : ZMod p :=
  c.ephemeral ^ (p - 1 - a) * c.maskedMessage

/-- Decryption correctness for classical ElGamal over `ZMod p` when `p` is prime and
`a ≤ p - 1`. -/
theorem classical_elgamal_decrypt_eq {p : ℕ} (hp : p.Prime) (α : (ZMod p)ˣ) (m : ZMod p)
    (a k : ℕ) (ha : a ≤ p - 1) :
    classicalDecrypt a (classicalEncrypt (classicalKeyGen p α a) m k) = m := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [classicalDecrypt, classicalEncrypt, classicalKeyGen, Units.val_pow_eq_pow_val]
  calc
    ((α : ZMod p) ^ k) ^ (p - 1 - a) * (m * ((α : ZMod p) ^ a) ^ k)
      = m * ((α : ZMod p) ^ (k * (p - 1 - a)) * (α : ZMod p) ^ (k * a)) := by
          rw [← pow_mul, ← pow_mul]
          ring
    _ = m * (α : ZMod p) ^ (k * (p - 1 - a + a)) := by
          rw [← pow_add, ← mul_add]
    _ = m * ((α : ZMod p) ^ (p - 1)) ^ k := by
          rw [Nat.sub_add_cancel ha, mul_comm k, pow_mul]
    _ = m := by
          rw [ZMod.pow_card_sub_one_eq_one α.isUnit.ne_zero, one_pow, mul_one]

/-- Unit-valued ciphertext `(γ, δ)` in `(ZMod p)ˣ × (ZMod p)ˣ` for classical ElGamal
encryption. -/
@[ext]
structure ClassicalUnitCiphertext (p : ℕ) where
  /-- Ephemeral unit `γ = α ^ k` in `(ZMod p)ˣ`. -/
  ephemeral : (ZMod p)ˣ
  /-- Masked message unit `δ = m * (α ^ a) ^ k` in `(ZMod p)ˣ`. -/
  maskedMessage : (ZMod p)ˣ

/-- Unit-valued classical ElGamal encryption of `m : (ZMod p)ˣ` under public key `pk` with
ephemeral exponent `k`. -/
def classicalUnitEncrypt {p : ℕ} (pk : ClassicalPublicKey p) (m : (ZMod p)ˣ) (k : ℕ) :
    ClassicalUnitCiphertext p :=
  ⟨pk.generator ^ k, m * pk.publicElement ^ k⟩

/-- Unit-valued classical ElGamal decryption of ciphertext `c` using private exponent `a`. -/
def classicalUnitDecrypt (p : ℕ) (a : ℕ) (c : ClassicalUnitCiphertext p) : (ZMod p)ˣ :=
  c.ephemeral ^ (p - 1 - a) * c.maskedMessage

/-- Decryption correctness for unit-valued classical ElGamal over `(ZMod p)ˣ` when `p` is
prime and `a ≤ p - 1`. -/
theorem classical_unit_elgamal_decrypt_eq {p : ℕ} (hp : p.Prime) (α m : (ZMod p)ˣ)
    (a k : ℕ) (ha : a ≤ p - 1) :
    classicalUnitDecrypt p a (classicalUnitEncrypt (classicalKeyGen p α a) m k) = m := by
  ext
  have h := classical_elgamal_decrypt_eq hp α (m : ZMod p) a k ha
  dsimp only [classicalDecrypt, classicalEncrypt, classicalKeyGen] at h
  simpa [classicalUnitDecrypt, classicalUnitEncrypt, classicalKeyGen] using h

/-! ### 2. Extended ElGamal over `ZMod.SecondUnits` (Case 1) -/

/-- The element of `ZMod.SecondUnits hθ₁` corresponding to `s : (ZMod n.totient)ˣ`, with
underlying unit `θ₁ ^ (s : ZMod n.totient).val`. -/
noncomputable def u2GeneratorFromExponent {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) (s : (ZMod n.totient)ˣ) :
    ZMod.SecondUnits hθ₁ :=
  (ZMod.secondUnitsMulEquiv hθ₁).symm s

/-- If `s : (ZMod n.totient)ˣ` is a primitive root unit modulo `n.totient`, then
`u2GeneratorFromExponent hθ₁ s` generates `ZMod.SecondUnits hθ₁`. -/
theorem isPrimitiveRoot_u2GeneratorFromExponent {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) {s : (ZMod n.totient)ˣ}
    (hs : ZMod.IsPrimitiveRootUnit n.totient s) :
    Subgroup.zpowers (u2GeneratorFromExponent hθ₁ s) = ⊤ := by
  rw [ZMod.isPrimitiveRootUnit_def] at hs
  let e := (ZMod.secondUnitsMulEquiv hθ₁).symm
  change Subgroup.zpowers (e.toMonoidHom s) = ⊤
  rw [← MonoidHom.map_zpowers e.toMonoidHom s, hs, ← MonoidHom.range_eq_map,
    MonoidHom.range_eq_top]
  exact e.surjective

/-- Public key `(s, s ^ a)` for Case 1 of the extended ElGamal cryptosystem over
`ZMod.SecondUnits hθ₁`. -/
@[ext]
structure U2Case1PublicKey {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) where
  /-- Generator exponent `s` in `(ZMod n.totient)ˣ`. -/
  generatorExponent : (ZMod n.totient)ˣ
  /-- Public exponent `f = s ^ a` in `(ZMod n.totient)ˣ`. -/
  publicExponent : (ZMod n.totient)ˣ

/-- Ciphertext `(q, δ)` in `(ZMod n.totient)ˣ × (ZMod n)ˣ` for Case 1 of the extended
ElGamal cryptosystem over the second group of units. -/
@[ext]
structure U2Case1Ciphertext (n : ℕ) where
  /-- Ephemeral exponent `q = s ^ k` in `(ZMod n.totient)ˣ`. -/
  ephemeralExponent : (ZMod n.totient)ˣ
  /-- Masked message `δ = m ^ (f ^ k)` in `(ZMod n)ˣ`. -/
  maskedMessage : (ZMod n)ˣ

/-- Case 1 key generation over `ZMod.SecondUnits hθ₁` producing `(s, s ^ a)`. -/
def u2Case1KeyGen {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) (s : (ZMod n.totient)ˣ) (a : ℕ) :
    U2Case1PublicKey hθ₁ :=
  ⟨s, s ^ a⟩

/-- Case 1 encryption of a second unit `m : ZMod.SecondUnits hθ₁` under public key `pk`
with ephemeral exponent `k`. -/
noncomputable def u2Case1Encrypt {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) (pk : U2Case1PublicKey hθ₁)
    (m : ZMod.SecondUnits hθ₁) (k : ℕ) : U2Case1Ciphertext n :=
  ⟨pk.generatorExponent ^ k,
    ZMod.secondMul hθ₁ m.val
      (θ₁ ^ ((pk.publicExponent ^ k : (ZMod n.totient)ˣ) : ZMod n.totient).val)⟩

/-- Case 1 decryption of ciphertext `c` using private key `a`. -/
noncomputable def u2Case1Decrypt {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) (a : ℕ) (c : U2Case1Ciphertext n) :
    (ZMod n)ˣ :=
  ZMod.secondMul hθ₁ c.maskedMessage
    (θ₁ ^ ((c.ephemeralExponent ^ (n.totient.totient - a) : (ZMod n.totient)ˣ) :
      ZMod n.totient).val)

/-- Decryption correctness for Case 1 of the extended ElGamal cryptosystem over
`ZMod.SecondUnits hθ₁` when `a ≤ n.totient.totient`. -/
theorem u2_case1_elgamal_decrypt_eq {n : ℕ} [NeZero n] {θ₁ : (ZMod n)ˣ}
    (hθ₁ : ZMod.IsPrimitiveRootUnit n θ₁) (s : (ZMod n.totient)ˣ)
    (m : ZMod.SecondUnits hθ₁) (a k : ℕ) (ha : a ≤ n.totient.totient) :
    u2Case1Decrypt hθ₁ a (u2Case1Encrypt hθ₁ (u2Case1KeyGen hθ₁ s a) m k) = m.val := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let u : (ZMod n.totient)ˣ := (s ^ a) ^ k
  let v : (ZMod n.totient)ˣ := (s ^ k) ^ (n.totient.totient - a)
  have huv : u * v = 1 := by
    calc
      u * v = s ^ (k * a) * s ^ (k * (n.totient.totient - a)) := by
            simp only [u, v, ← pow_mul, mul_comm a k]
      _ = s ^ (k * (a + (n.totient.totient - a))) := by
            rw [← pow_add, ← mul_add]
      _ = (s ^ n.totient.totient) ^ k := by
            rw [Nat.add_sub_of_le ha, mul_comm k, pow_mul]
      _ = 1 := by
            rw [ZMod.pow_totient s, one_pow]
  have hθpow :
      ZMod.secondMul hθ₁ (θ₁ ^ (u : ZMod n.totient).val) (θ₁ ^ (v : ZMod n.totient).val) =
        θ₁ := by
    calc
      ZMod.secondMul hθ₁ (θ₁ ^ (u : ZMod n.totient).val) (θ₁ ^ (v : ZMod n.totient).val)
        = (θ₁ ^ (u : ZMod n.totient).val) ^ (v : ZMod n.totient).val := by
            rw [ZMod.secondMul_pow_generator, pow_mul]
      _ = θ₁ ^ ((u * v : (ZMod n.totient)ˣ) : ZMod n.totient).val :=
            (TauCeti.pow_val_mul hθ₁.pow_totient_eq_one u v).symm
      _ = θ₁ := by
            rw [huv, Units.val_one, TauCeti.pow_val_one hθ₁.pow_totient_eq_one]
  calc
    u2Case1Decrypt hθ₁ a (u2Case1Encrypt hθ₁ (u2Case1KeyGen hθ₁ s a) m k)
      = ZMod.secondMul hθ₁
          (ZMod.secondMul hθ₁ m.val (θ₁ ^ (u : ZMod n.totient).val))
          (θ₁ ^ (v : ZMod n.totient).val) := rfl
    _ = ZMod.secondMul hθ₁ m.val
          (ZMod.secondMul hθ₁ (θ₁ ^ (u : ZMod n.totient).val)
            (θ₁ ^ (v : ZMod n.totient).val)) :=
          ZMod.secondMul_assoc hθ₁ _ _ _
    _ = ZMod.secondMul hθ₁ m.val θ₁ := by rw [hθpow]
    _ = m.val := ZMod.secondMul_generator_right hθ₁ m.val

/-! ### 3. Extended ElGamal over the Second Group of Units for `n = 3 * p` (Case 2) -/

private lemma coprime_three_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.Coprime 3 p :=
  Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd => by
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
    omega

/-- For any prime `p > 3`, the unit group `(ZMod (3 * p))ˣ` is not cyclic. -/
theorem not_isCyclic_units_three_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ IsCyclic (ZMod (3 * p))ˣ := by
  rw [ZMod.isCyclic_units_iff]
  rintro (h | h | h | h | ⟨q, m, hq, -, -, h | h⟩)
  · omega
  · omega
  · omega
  · omega
  · have hq3 : 3 = q :=
      (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (Nat.prime_three.dvd_of_dvd_pow (h ▸ dvd_mul_right 3 p))
    subst hq3
    have hp_eq : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow (h ▸ dvd_mul_left p 3))
    omega
  · have h2 : 2 ∣ 3 * p := h ▸ dvd_mul_right 2 (q ^ m)
    rcases Nat.prime_two.dvd_mul.mp h2 with h23 | h2p
    · exact absurd h23 (by decide)
    · have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
      omega

/-- For any prime `p > 3`, the unit group `(ZMod (3 * p).totient)ˣ` is not cyclic, since
`(3 * p).totient = 2 * (p - 1)` is a multiple of `4` strictly greater than `4`. -/
theorem not_isCyclic_units_totient_three_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ IsCyclic (ZMod (3 * p).totient)ˣ := by
  have hcop := coprime_three_of_prime_gt_three hp hp3
  have htot : (3 * p).totient = 2 * (p - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, Nat.totient_prime hp]
  obtain ⟨k, hk⟩ : 2 ∣ p - 1 := Even.two_dvd (hp.even_sub_one (by omega))
  rw [htot, hk, ← mul_assoc, show 2 * 2 = 4 from rfl, ZMod.isCyclic_units_four_mul_iff]
  omega

/-- Across the Chinese remainder decomposition `ZMod (3 * p) ≃+* ZMod 3 × ZMod p`, the
product of second-level unit groups `(ZMod 2)ˣ × (ZMod (p - 1))ˣ` is cyclic whenever
`(ZMod (p - 1))ˣ` is cyclic. -/
theorem isCyclic_prod_units_three_mul_prime {p : ℕ} (hcyc : IsCyclic (ZMod (p - 1))ˣ) :
    IsCyclic ((ZMod 2)ˣ × (ZMod (p - 1))ˣ) := by
  have hsub : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
  let e : (ZMod 2)ˣ × (ZMod (p - 1))ˣ ≃* (ZMod (p - 1))ˣ :=
    { toFun := Prod.snd
      invFun := fun y => (1, y)
      left_inv := fun ⟨x, y⟩ => Prod.ext (hsub x).symm rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact e.isCyclic.mpr hcyc

/-- For a prime `p`, if `(ZMod (p - 1))ˣ` is cyclic, then `(ZMod p.totient)ˣ` is cyclic. -/
theorem isCyclic_units_totient_prime {p : ℕ} (hp : p.Prime)
    (hcyc : IsCyclic (ZMod (p - 1))ˣ) :
    IsCyclic (ZMod p.totient)ˣ := by
  rw [Nat.totient_prime hp]
  exact hcyc

/-- Generator `θ` of the cyclic subgroup in Case 2 (`n = 3 * p`), obtained via the Chinese
Remainder Theorem as the unique unit in `(ZMod (3 * p))ˣ` congruent to `2` modulo `3` and to
`θ₁ ^ (s : ZMod (p - 1)).val` modulo `p`. -/
noncomputable def u2Case2CrtGenerator {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (θ₁ : (ZMod p)ˣ) (s : (ZMod (p - 1))ˣ) : (ZMod (3 * p))ˣ :=
  ((Units.mapEquiv
    (ZMod.chineseRemainder
      (Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd => by
        obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
        omega)).toMulEquiv).trans
    MulEquiv.prodUnits).symm
    (ZMod.unitOfCoprime 2 (by decide), θ₁ ^ (s : ZMod (p - 1)).val)

/-- The Case 2 Chinese remainder generator `u2Case2CrtGenerator hp hp3 θ₁ s` reduces to `2`
modulo `3`. -/
theorem u2Case2CrtGenerator_cast_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (θ₁ : (ZMod p)ˣ) (s : (ZMod (p - 1))ˣ) :
    ((u2Case2CrtGenerator hp hp3 θ₁ s : ZMod (3 * p)).cast : ZMod 3) = 2 := by
  let hcop := coprime_three_of_prime_gt_three hp hp3
  let e := (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have h1 : ((e (u2Case2CrtGenerator hp hp3 θ₁ s)).1 : ZMod 3) = 2 := by
    rw [show u2Case2CrtGenerator hp hp3 θ₁ s =
        e.symm (ZMod.unitOfCoprime 2 (by decide), θ₁ ^ (s : ZMod (p - 1)).val) from rfl,
      e.apply_symm_apply]
    simp
  have hcast : ((e (u2Case2CrtGenerator hp hp3 θ₁ s)).1 : ZMod 3) =
      ((u2Case2CrtGenerator hp hp3 θ₁ s : ZMod (3 * p)).cast : ZMod 3) := by
    generalize u2Case2CrtGenerator hp hp3 θ₁ s = y
    change (ZMod.chineseRemainder hcop (y : ZMod (3 * p))).1 =
      ((y : ZMod (3 * p)).cast : ZMod 3)
    rw [← Prod.fst_zmod_cast (y : ZMod (3 * p)) (R := ZMod 3) (S := ZMod p)]
    rfl
  exact hcast.symm.trans h1

/-- The Case 2 Chinese remainder generator `u2Case2CrtGenerator hp hp3 θ₁ s` reduces to
`θ₁ ^ (s : ZMod (p - 1)).val` modulo `p`. -/
theorem u2Case2CrtGenerator_cast_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (θ₁ : (ZMod p)ˣ) (s : (ZMod (p - 1))ˣ) :
    ((u2Case2CrtGenerator hp hp3 θ₁ s : ZMod (3 * p)).cast : ZMod p) =
      θ₁ ^ (s : ZMod (p - 1)).val := by
  let hcop := coprime_three_of_prime_gt_three hp hp3
  let e := (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have h2 : ((e (u2Case2CrtGenerator hp hp3 θ₁ s)).2 : ZMod p) =
      θ₁ ^ (s : ZMod (p - 1)).val := by
    rw [show u2Case2CrtGenerator hp hp3 θ₁ s =
        e.symm (ZMod.unitOfCoprime 2 (by decide), θ₁ ^ (s : ZMod (p - 1)).val) from rfl,
      e.apply_symm_apply]
    rfl
  have hcast : ((e (u2Case2CrtGenerator hp hp3 θ₁ s)).2 : ZMod p) =
      ((u2Case2CrtGenerator hp hp3 θ₁ s : ZMod (3 * p)).cast : ZMod p) := by
    generalize u2Case2CrtGenerator hp hp3 θ₁ s = y
    change (ZMod.chineseRemainder hcop (y : ZMod (3 * p))).2 =
      ((y : ZMod (3 * p)).cast : ZMod p)
    rw [← Prod.snd_zmod_cast (y : ZMod (3 * p)) (R := ZMod 3) (S := ZMod p)]
    rfl
  exact hcast.symm.trans h2

/-- Public key `(θ₁, s, s ^ a)` for Case 2 of the extended ElGamal cryptosystem over
`ZMod (3 * p)`. -/
@[ext]
structure U2Case2PublicKey (p : ℕ) where
  /-- Primitive root unit `θ₁` of `(ZMod p)ˣ`. -/
  generatorModPrime : (ZMod p)ˣ
  /-- Generator exponent `s` in `(ZMod (p - 1))ˣ`. -/
  generatorExponent : (ZMod (p - 1))ˣ
  /-- Public exponent `f = s ^ a` in `(ZMod (p - 1))ˣ`. -/
  publicExponent : (ZMod (p - 1))ˣ

/-- Ciphertext `(q, δ)` in `(ZMod (p - 1))ˣ × (ZMod p)ˣ` for Case 2 of the extended ElGamal
cryptosystem over `ZMod (3 * p)`. -/
@[ext]
structure U2Case2Ciphertext (p : ℕ) where
  /-- Ephemeral exponent `q = s ^ k` in `(ZMod (p - 1))ˣ`. -/
  ephemeralExponent : (ZMod (p - 1))ˣ
  /-- Masked message `δ = m ^ (f ^ k)` in `(ZMod p)ˣ`. -/
  maskedMessage : (ZMod p)ˣ

/-- Case 2 key generation over `ZMod (3 * p)` producing `(θ₁, s, s ^ a)`. -/
def u2Case2KeyGen (p : ℕ) (θ₁ : (ZMod p)ˣ) (s : (ZMod (p - 1))ˣ) (a : ℕ) :
    U2Case2PublicKey p :=
  ⟨θ₁, s, s ^ a⟩

/-- Case 2 encryption of `m : (ZMod p)ˣ` under public key `pk` with ephemeral exponent `k`. -/
def u2Case2Encrypt {p : ℕ} (pk : U2Case2PublicKey p) (m : (ZMod p)ˣ) (k : ℕ) :
    U2Case2Ciphertext p :=
  ⟨pk.generatorExponent ^ k,
    m ^ ((pk.publicExponent ^ k : (ZMod (p - 1))ˣ) : ZMod (p - 1)).val⟩

/-- Case 2 decryption of ciphertext `c` using private key `a`. -/
def u2Case2Decrypt {p : ℕ} (a : ℕ) (c : U2Case2Ciphertext p) : (ZMod p)ˣ :=
  c.maskedMessage ^
    ((c.ephemeralExponent ^ ((p - 1).totient - a) : (ZMod (p - 1))ˣ) : ZMod (p - 1)).val

/-- Decryption correctness for Case 2 of the extended ElGamal cryptosystem when `p` is prime
and `a ≤ (p - 1).totient`. -/
theorem u2_case2_elgamal_decrypt_eq {p : ℕ} (hp : p.Prime) (θ₁ m : (ZMod p)ˣ)
    (s : (ZMod (p - 1))ˣ) (a k : ℕ) (ha : a ≤ (p - 1).totient) :
    u2Case2Decrypt a (u2Case2Encrypt (u2Case2KeyGen p θ₁ s a) m k) = m := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  have hm : m ^ (p - 1) = 1 := by
    rw [← ZMod.card_units p]
    exact pow_card_eq_one
  let u : (ZMod (p - 1))ˣ := (s ^ a) ^ k
  let v : (ZMod (p - 1))ˣ := (s ^ k) ^ ((p - 1).totient - a)
  have huv : u * v = 1 := by
    calc
      u * v = s ^ (k * a) * s ^ (k * ((p - 1).totient - a)) := by
            simp only [u, v, ← pow_mul, mul_comm a k]
      _ = s ^ (k * (a + ((p - 1).totient - a))) := by
            rw [← pow_add, ← mul_add]
      _ = (s ^ (p - 1).totient) ^ k := by
            rw [Nat.add_sub_of_le ha, mul_comm k, pow_mul]
      _ = 1 := by
            rw [ZMod.pow_totient s, one_pow]
  calc
    u2Case2Decrypt a (u2Case2Encrypt (u2Case2KeyGen p θ₁ s a) m k)
      = (m ^ (u : ZMod (p - 1)).val) ^ (v : ZMod (p - 1)).val := rfl
    _ = m ^ ((u * v : (ZMod (p - 1))ˣ) : ZMod (p - 1)).val :=
          (TauCeti.pow_val_mul hm u v).symm
    _ = m := by
          rw [huv, Units.val_one, TauCeti.pow_val_one hm]

end Papers.arxiv_2504_15202
