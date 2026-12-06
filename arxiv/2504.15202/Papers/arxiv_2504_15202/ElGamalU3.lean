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

public import Papers.arxiv_2504_15202.ConstructionU3

/-!
# ElGamal Cryptosystem over the Third Group of Units $U^3(\mathbb{Z}_n)$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
ElGamal public-key cryptosystem over the third group of units $U^3(\mathbb{Z}_n)$
(`ZMod.ThirdUnits hg₁ hg₂`), following Section 4 of Hamza, EL Hindi, Kadri, Kadri, and Awad
(`arXiv:2504.15202v1`), together with the worked numerical example at $n = 81 = 3^4$ and a
fixed-base counterexample to the Section 3 generator formula when $\varphi^3(n) > 2$.

## Main declarations

* Cryptosystem data types, algorithms, and API lemmas:
  `Papers.arxiv_2504_15202.U3PublicKey`, `Papers.arxiv_2504_15202.U3Ciphertext`,
  `Papers.arxiv_2504_15202.u3KeyGen`, `Papers.arxiv_2504_15202.u3KeyGen_def`,
  `Papers.arxiv_2504_15202.u3KeyGen_generator`,
  `Papers.arxiv_2504_15202.u3KeyGen_publicElement`,
  `Papers.arxiv_2504_15202.u3Encrypt`, `Papers.arxiv_2504_15202.u3Encrypt_def`,
  `Papers.arxiv_2504_15202.u3Encrypt_ephemeral`,
  `Papers.arxiv_2504_15202.u3Encrypt_maskedMessage`,
  `Papers.arxiv_2504_15202.u3Decrypt`, `Papers.arxiv_2504_15202.u3Decrypt_def`,
  `Papers.arxiv_2504_15202.u3KeyGenZPow`, `Papers.arxiv_2504_15202.u3KeyGenZPow_def`,
  `Papers.arxiv_2504_15202.u3KeyGenZPow_generator`,
  `Papers.arxiv_2504_15202.u3KeyGenZPow_publicElement`,
  `Papers.arxiv_2504_15202.u3EncryptZPow`, `Papers.arxiv_2504_15202.u3EncryptZPow_def`,
  `Papers.arxiv_2504_15202.u3EncryptZPow_ephemeral`,
  `Papers.arxiv_2504_15202.u3EncryptZPow_maskedMessage`,
  `Papers.arxiv_2504_15202.u3DecryptZPow`, `Papers.arxiv_2504_15202.u3DecryptZPow_def`.
* Shared secret, decryption correctness, and private-key discrete logarithm relation:
  `Papers.arxiv_2504_15202.u3_elgamal_shared_secret`,
  `Papers.arxiv_2504_15202.u3_elgamal_decrypt_eq`,
  `Papers.arxiv_2504_15202.u3_elgamal_roundtrip`,
  `Papers.arxiv_2504_15202.u3_elgamal_roundtrip_bounded`,
  `Papers.arxiv_2504_15202.u3_elgamal_zpow_roundtrip`,
  `Papers.arxiv_2504_15202.u3_elgamal_publicKey_dlog_eq`.
* Worked example at `n = 81` and fixed-base generator counterexample:
  `Papers.arxiv_2504_15202.ex2G1`, `Papers.arxiv_2504_15202.ex2G2`,
  `Papers.arxiv_2504_15202.ex2G3`, `Papers.arxiv_2504_15202.ex2HG1`,
  `Papers.arxiv_2504_15202.ex2HG2`, `Papers.arxiv_2504_15202.ex2HG3`,
  `Papers.arxiv_2504_15202.ex2ThirtyTwo`, `Papers.arxiv_2504_15202.ex2Fifty`,
  `Papers.arxiv_2504_15202.ex2FiftyNine`, `Papers.arxiv_2504_15202.ex2TwentyThree`,
  `Papers.arxiv_2504_15202.ex2Five`, `Papers.arxiv_2504_15202.ex2SeventySeven`,
  `Papers.arxiv_2504_15202.ex2ThirtyTwo_coe`, `Papers.arxiv_2504_15202.ex2Fifty_coe`,
  `Papers.arxiv_2504_15202.ex2FiftyNine_coe`,
  `Papers.arxiv_2504_15202.ex2TwentyThree_coe`, `Papers.arxiv_2504_15202.ex2Five_coe`,
  `Papers.arxiv_2504_15202.ex2SeventySeven_coe`,
  `Papers.arxiv_2504_15202.example_two_table`,
  `Papers.arxiv_2504_15202.example_two_elements`,
  `Papers.arxiv_2504_15202.example_two_elgamal`,
  `Papers.arxiv_2504_15202.example_two_oplus_vs_otimes`,
  `Papers.arxiv_2504_15202.ex2_oplus_not_mem_thirdUnits`,
  `Papers.arxiv_2504_15202.theorem_two_fixed_bases_counterexample_n81`.

## Source correspondence

* `final_bs_paper.tex` (`arXiv:2504.15202v1`, Section 4):
  - Key Generation, Encryption, and Decryption algorithms over $U^3(\mathbb{Z}_n)$:
    `U3PublicKey`, `U3Ciphertext`, `u3KeyGen`, `u3Encrypt`, `u3Decrypt`,
    `u3KeyGenZPow`, `u3EncryptZPow`, `u3DecryptZPow`.
  - Decryption correctness theorem (`s = B^a = A^b = g^{ab}` and `k = X ⊗ s⁻¹ = m`):
    `u3_elgamal_shared_secret`, `u3_elgamal_decrypt_eq`, `u3_elgamal_roundtrip`,
    `u3_elgamal_roundtrip_bounded`, `u3_elgamal_zpow_roundtrip`,
    `u3_elgamal_publicKey_dlog_eq`.
  - Worked example for $n = 3^4 = 81$ ($U^3(\mathbb{Z}_{81}) \approx \mathbb{Z}_6$):
    `ex2G1`, `ex2G2`, `ex2G3`, `ex2HG1`, `ex2HG2`, `ex2HG3`,
    `ex2ThirtyTwo`, `ex2Fifty`, `ex2FiftyNine`, `ex2TwentyThree`, `ex2Five`,
    `ex2SeventySeven`, `example_two_table`, `example_two_elements`,
    `example_two_elgamal`, `example_two_oplus_vs_otimes`,
    `ex2_oplus_not_mem_thirdUnits`.
  - Fixed-base counterexample to the Section 3 proof claim `f(g) = 1` at `n = 81`:
    `theorem_two_fixed_bases_counterexample_n81`.

## Formalization Notes

None in Section 4 (`arXiv:2504.15202v1`). See `README.md#formalization-notes` for two
Section 3 statement/proof notes witnessed at `n = 81`:
1. In the Section 3 generator theorem proof, `f(g)` need not equal `1` for fixed
   `(g₁, g₂, g₃)` when $\varphi(\varphi(\varphi(n))) > 2$
   (`theorem_two_fixed_bases_counterexample_n81`).
2. In Section 3 Definition 1(1), $U^3(\mathbb{Z}_n)$ is not closed under $\oplus$ in general
   (`example_two_oplus_vs_otimes`, `ex2_oplus_not_mem_thirdUnits`).
-/

@[expose] public section

namespace Papers.arxiv_2504_15202

open PaperLib

/-! ### 1. ElGamal Cryptosystem over $U^3(\mathbb{Z}_n)$ -/

/-- Public key `(g, B)` for the ElGamal cryptosystem over `ZMod.ThirdUnits hg₁ hg₂`, consisting
of a public group element `generator` and public key element `publicElement = g ^ b`. -/
@[ext]
structure U3PublicKey {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) where
  /-- Public generator `g` of `ZMod.ThirdUnits hg₁ hg₂`. -/
  generator : ZMod.ThirdUnits hg₁ hg₂
  /-- Public key element `B = g ^ b` in `ZMod.ThirdUnits hg₁ hg₂`. -/
  publicElement : ZMod.ThirdUnits hg₁ hg₂

/-- Ciphertext `(A, X)` in `ZMod.ThirdUnits hg₁ hg₂ × ZMod.ThirdUnits hg₁ hg₂` for the ElGamal
cryptosystem over `ZMod.ThirdUnits hg₁ hg₂`. -/
@[ext]
structure U3Ciphertext {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) where
  /-- Ephemeral element `A = g ^ a` in `ZMod.ThirdUnits hg₁ hg₂`. -/
  ephemeral : ZMod.ThirdUnits hg₁ hg₂
  /-- Masked message `X = m ⊗ B ^ a` in `ZMod.ThirdUnits hg₁ hg₂`. -/
  maskedMessage : ZMod.ThirdUnits hg₁ hg₂

/-- ElGamal key generation over `ZMod.ThirdUnits hg₁ hg₂`, producing the public key
`(g, u3Pow hg₁ hg₂ hg₃ g b)` from `g` and natural private key `b`. -/
noncomputable def u3KeyGen {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℕ) : U3PublicKey hg₁ hg₂ :=
  ⟨g, u3Pow hg₁ hg₂ hg₃ g b⟩

/-- Unfolding identity for `u3KeyGen`. -/
theorem u3KeyGen_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℕ) :
    u3KeyGen hg₁ hg₂ hg₃ g b = ⟨g, u3Pow hg₁ hg₂ hg₃ g b⟩ :=
  rfl

/-- The generator field of `u3KeyGen hg₁ hg₂ hg₃ g b` is `g`. -/
@[simp]
theorem u3KeyGen_generator {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℕ) :
    (u3KeyGen hg₁ hg₂ hg₃ g b).generator = g :=
  rfl

/-- The public element field of `u3KeyGen hg₁ hg₂ hg₃ g b` is `u3Pow hg₁ hg₂ hg₃ g b`. -/
@[simp]
theorem u3KeyGen_publicElement {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℕ) :
    (u3KeyGen hg₁ hg₂ hg₃ g b).publicElement = u3Pow hg₁ hg₂ hg₃ g b :=
  rfl

/-- ElGamal encryption of `m : ZMod.ThirdUnits hg₁ hg₂` under public key `pk` with natural
ephemeral exponent `a`, producing `(pk.generator ^ a, m ⊗ pk.publicElement ^ a)`. -/
noncomputable def u3Encrypt {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℕ) :
    U3Ciphertext hg₁ hg₂ :=
  ⟨u3Pow hg₁ hg₂ hg₃ pk.generator a,
    u3Otimes hg₁ hg₂ hg₃ m (u3Pow hg₁ hg₂ hg₃ pk.publicElement a)⟩

/-- Unfolding identity for `u3Encrypt`. -/
theorem u3Encrypt_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℕ) :
    u3Encrypt hg₁ hg₂ hg₃ pk m a =
      ⟨u3Pow hg₁ hg₂ hg₃ pk.generator a,
        u3Otimes hg₁ hg₂ hg₃ m (u3Pow hg₁ hg₂ hg₃ pk.publicElement a)⟩ :=
  rfl

/-- The ephemeral field of `u3Encrypt hg₁ hg₂ hg₃ pk m a` is `u3Pow hg₁ hg₂ hg₃ pk.generator a`. -/
@[simp]
theorem u3Encrypt_ephemeral {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℕ) :
    (u3Encrypt hg₁ hg₂ hg₃ pk m a).ephemeral = u3Pow hg₁ hg₂ hg₃ pk.generator a :=
  rfl

/-- The masked message field of `u3Encrypt hg₁ hg₂ hg₃ pk m a` is
`u3Otimes hg₁ hg₂ hg₃ m (u3Pow hg₁ hg₂ hg₃ pk.publicElement a)`. -/
@[simp]
theorem u3Encrypt_maskedMessage {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℕ) :
    (u3Encrypt hg₁ hg₂ hg₃ pk m a).maskedMessage =
      u3Otimes hg₁ hg₂ hg₃ m (u3Pow hg₁ hg₂ hg₃ pk.publicElement a) :=
  rfl

/-- ElGamal decryption of ciphertext `c : U3Ciphertext hg₁ hg₂` using natural private key `b`,
computing `c.maskedMessage ⊗ (c.ephemeral ^ b)⁻¹`. -/
noncomputable def u3Decrypt {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (b : ℕ) (c : U3Ciphertext hg₁ hg₂) : ZMod.ThirdUnits hg₁ hg₂ :=
  u3Otimes hg₁ hg₂ hg₃ c.maskedMessage (u3Pow hg₁ hg₂ hg₃ c.ephemeral b)⁻¹

/-- Unfolding identity for `u3Decrypt`. -/
theorem u3Decrypt_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (b : ℕ) (c : U3Ciphertext hg₁ hg₂) :
    u3Decrypt hg₁ hg₂ hg₃ b c =
      u3Otimes hg₁ hg₂ hg₃ c.maskedMessage (u3Pow hg₁ hg₂ hg₃ c.ephemeral b)⁻¹ :=
  rfl

/-- Integer-exponent ElGamal key generation over `ZMod.ThirdUnits hg₁ hg₂`, producing the public
key `(g, u3ZPow hg₁ hg₂ hg₃ g b)` from `g` and integer private key `b`. -/
noncomputable def u3KeyGenZPow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℤ) : U3PublicKey hg₁ hg₂ :=
  ⟨g, u3ZPow hg₁ hg₂ hg₃ g b⟩

/-- Unfolding identity for `u3KeyGenZPow`. -/
theorem u3KeyGenZPow_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℤ) :
    u3KeyGenZPow hg₁ hg₂ hg₃ g b = ⟨g, u3ZPow hg₁ hg₂ hg₃ g b⟩ :=
  rfl

/-- The generator field of `u3KeyGenZPow hg₁ hg₂ hg₃ g b` is `g`. -/
@[simp]
theorem u3KeyGenZPow_generator {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℤ) :
    (u3KeyGenZPow hg₁ hg₂ hg₃ g b).generator = g :=
  rfl

/-- The public element field of `u3KeyGenZPow hg₁ hg₂ hg₃ g b` is `u3ZPow hg₁ hg₂ hg₃ g b`. -/
@[simp]
theorem u3KeyGenZPow_publicElement {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (b : ℤ) :
    (u3KeyGenZPow hg₁ hg₂ hg₃ g b).publicElement = u3ZPow hg₁ hg₂ hg₃ g b :=
  rfl

/-- Integer-exponent ElGamal encryption of `m : ZMod.ThirdUnits hg₁ hg₂` under public key `pk`
with integer ephemeral exponent `a`. -/
noncomputable def u3EncryptZPow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℤ) :
    U3Ciphertext hg₁ hg₂ :=
  ⟨u3ZPow hg₁ hg₂ hg₃ pk.generator a,
    u3Otimes hg₁ hg₂ hg₃ m (u3ZPow hg₁ hg₂ hg₃ pk.publicElement a)⟩

/-- Unfolding identity for `u3EncryptZPow`. -/
theorem u3EncryptZPow_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℤ) :
    u3EncryptZPow hg₁ hg₂ hg₃ pk m a =
      ⟨u3ZPow hg₁ hg₂ hg₃ pk.generator a,
        u3Otimes hg₁ hg₂ hg₃ m (u3ZPow hg₁ hg₂ hg₃ pk.publicElement a)⟩ :=
  rfl

/-- The ephemeral field of `u3EncryptZPow hg₁ hg₂ hg₃ pk m a` is
`u3ZPow hg₁ hg₂ hg₃ pk.generator a`. -/
@[simp]
theorem u3EncryptZPow_ephemeral {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℤ) :
    (u3EncryptZPow hg₁ hg₂ hg₃ pk m a).ephemeral = u3ZPow hg₁ hg₂ hg₃ pk.generator a :=
  rfl

/-- The masked message field of `u3EncryptZPow hg₁ hg₂ hg₃ pk m a` is
`u3Otimes hg₁ hg₂ hg₃ m (u3ZPow hg₁ hg₂ hg₃ pk.publicElement a)`. -/
@[simp]
theorem u3EncryptZPow_maskedMessage {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (pk : U3PublicKey hg₁ hg₂) (m : ZMod.ThirdUnits hg₁ hg₂) (a : ℤ) :
    (u3EncryptZPow hg₁ hg₂ hg₃ pk m a).maskedMessage =
      u3Otimes hg₁ hg₂ hg₃ m (u3ZPow hg₁ hg₂ hg₃ pk.publicElement a) :=
  rfl

/-- Integer-exponent ElGamal decryption of ciphertext `c : U3Ciphertext hg₁ hg₂` using integer
private key `b`. -/
noncomputable def u3DecryptZPow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (b : ℤ) (c : U3Ciphertext hg₁ hg₂) : ZMod.ThirdUnits hg₁ hg₂ :=
  u3Otimes hg₁ hg₂ hg₃ c.maskedMessage (u3ZPow hg₁ hg₂ hg₃ c.ephemeral b)⁻¹

/-- Unfolding identity for `u3DecryptZPow`. -/
theorem u3DecryptZPow_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (b : ℤ) (c : U3Ciphertext hg₁ hg₂) :
    u3DecryptZPow hg₁ hg₂ hg₃ b c =
      u3Otimes hg₁ hg₂ hg₃ c.maskedMessage (u3ZPow hg₁ hg₂ hg₃ c.ephemeral b)⁻¹ :=
  rfl

/-! ### 2. Shared Secret and Decryption Correctness -/

/-- Shared secret commutativity and product-exponent law in `ZMod.ThirdUnits hg₁ hg₂`:
`(g ^ b) ^ a = (g ^ a) ^ b` and `(g ^ b) ^ a = g ^ (a * b)`. -/
theorem u3_elgamal_shared_secret {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g : ZMod.ThirdUnits hg₁ hg₂) (a b : ℕ) :
    u3Pow hg₁ hg₂ hg₃ (u3Pow hg₁ hg₂ hg₃ g b) a =
        u3Pow hg₁ hg₂ hg₃ (u3Pow hg₁ hg₂ hg₃ g a) b ∧
      u3Pow hg₁ hg₂ hg₃ (u3Pow hg₁ hg₂ hg₃ g b) a = u3Pow hg₁ hg₂ hg₃ g (a * b) := by
  simp only [u3Pow_eq_pow, ← pow_mul, mul_comm a b, and_self]

/-- Decryption correctness in equation form: for any generator `g` of `ZMod.ThirdUnits hg₁ hg₂`,
message `m`, and exponents `a, b : ℕ`, if `k = (m ⊗ (g ^ b) ^ a) ⊗ ((g ^ b) ^ a)⁻¹`, then
`k = m`. -/
theorem u3_elgamal_decrypt_eq {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    {g : ZMod.ThirdUnits hg₁ hg₂} (hg : Subgroup.zpowers g = ⊤)
    (m : ZMod.ThirdUnits hg₁ hg₂) (a b : ℕ) {k : ZMod.ThirdUnits hg₁ hg₂}
    (hk : k = u3Otimes hg₁ hg₂ hg₃
      (u3Otimes hg₁ hg₂ hg₃ m (u3Pow hg₁ hg₂ hg₃ (u3Pow hg₁ hg₂ hg₃ g b) a))
      (u3Pow hg₁ hg₂ hg₃ (u3Pow hg₁ hg₂ hg₃ g b) a)⁻¹) :
    k = m := by
  rw [hk, (u3_elgamal_shared_secret hg₁ hg₂ hg₃ g a b).2,
    (u3_generator_fixed_bases_char hg₁ hg₂ hg₃ hg).2,
    u3Otimes_eq_mul, u3Otimes_eq_mul, mul_inv_cancel_right]

/-- End-to-end roundtrip correctness of ElGamal key generation, encryption, and decryption over
`ZMod.ThirdUnits hg₁ hg₂` for arbitrary natural exponents `a` and `b`. -/
theorem u3_elgamal_roundtrip {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g m : ZMod.ThirdUnits hg₁ hg₂) (a b : ℕ) :
    u3Decrypt hg₁ hg₂ hg₃ b (u3Encrypt hg₁ hg₂ hg₃ (u3KeyGen hg₁ hg₂ hg₃ g b) m a) = m := by
  dsimp only [u3Decrypt, u3Encrypt, u3KeyGen]
  rw [(u3_elgamal_shared_secret hg₁ hg₂ hg₃ g a b).1]
  simp only [u3Otimes_eq_mul, mul_inv_cancel_right]

private lemma thirdUnits_pow_totient_eq_one {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂)
    (x : ZMod.ThirdUnits hg₁ hg₂) :
    x ^ n.totient.totient.totient = 1 := by
  rw [← u3_card_eq hg₁ hg₂]
  exact pow_card_eq_one

private lemma thirdUnits_pow_sub_eq_inv {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂)
    (x : ZMod.ThirdUnits hg₁ hg₂) {k : ℕ}
    (hk : k ≤ n.totient.totient.totient) :
    x ^ (n.totient.totient.totient - k) = (x ^ k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, Nat.sub_add_cancel hk, thirdUnits_pow_totient_eq_one hg₁ hg₂ x]

/-- Bounded-exponent roundtrip correctness of ElGamal key generation, encryption, and decryption
over `ZMod.ThirdUnits hg₁ hg₂` when `g` generates `ZMod.ThirdUnits hg₁ hg₂` and
`1 ≤ a, b ≤ n.totient.totient.totient`. -/
theorem u3_elgamal_roundtrip_bounded {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    {g : ZMod.ThirdUnits hg₁ hg₂} (hg : Subgroup.zpowers g = ⊤)
    (m : ZMod.ThirdUnits hg₁ hg₂) {a b : ℕ}
    (ha₁ : 1 ≤ a) (ha₂ : a ≤ n.totient.totient.totient)
    (hb₁ : 1 ≤ b) (hb₂ : b ≤ n.totient.totient.totient) :
    u3Decrypt hg₁ hg₂ hg₃ b (u3Encrypt hg₁ hg₂ hg₃ (u3KeyGen hg₁ hg₂ hg₃ g b) m a) = m := by
  dsimp only [u3Decrypt, u3Encrypt, u3KeyGen]
  simp only [u3Otimes_eq_mul, u3Pow_eq_pow]
  rw [← thirdUnits_pow_sub_eq_inv hg₁ hg₂ (g ^ a) hb₂,
    ← inv_inv (g ^ a), ← thirdUnits_pow_sub_eq_inv hg₁ hg₂ g ha₂]
  conv_lhs =>
    arg 1
    arg 2
    arg 1
    arg 2
    rw [← Nat.sub_add_cancel hb₁]
  conv_lhs =>
    arg 1
    arg 2
    arg 2
    rw [← Nat.sub_add_cancel ha₁]
  rw [(u3_generator_fixed_bases_char hg₁ hg₂ hg₃ hg).2]
  apply u3LogMap_injective hg₁ hg₂ hg₃
  simp only [u3LogMap_mul, u3LogMap_inv, u3LogMap_pow, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub ha₁, Nat.cast_sub hb₁, Nat.cast_sub ha₂, Nat.cast_sub hb₂,
    ZMod.natCast_self, zero_sub]
  ring

/-- End-to-end roundtrip correctness of integer-exponent ElGamal key generation, encryption, and
decryption over `ZMod.ThirdUnits hg₁ hg₂` for arbitrary integer exponents `a` and `b`. -/
theorem u3_elgamal_zpow_roundtrip {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (g m : ZMod.ThirdUnits hg₁ hg₂) (a b : ℤ) :
    u3DecryptZPow hg₁ hg₂ hg₃ b
      (u3EncryptZPow hg₁ hg₂ hg₃ (u3KeyGenZPow hg₁ hg₂ hg₃ g b) m a) = m := by
  dsimp only [u3DecryptZPow, u3EncryptZPow, u3KeyGenZPow]
  simp only [u3Otimes_eq_mul, u3ZPow_eq_zpow, ← zpow_mul, mul_comm a b, mul_inv_cancel_right]

/-- When `g` generates `ZMod.ThirdUnits hg₁ hg₂`, `u3LogMap hg₁ hg₂ hg₃ g` is invertible in
`ZMod n.totient.totient.totient` and the private key `b` satisfies
`b = u3LogMap hg₁ hg₂ hg₃ (u3KeyGen hg₁ hg₂ hg₃ g b).publicElement * (u3LogMap hg₁ hg₂ hg₃ g)⁻¹`. -/
theorem u3_elgamal_publicKey_dlog_eq {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    {g : ZMod.ThirdUnits hg₁ hg₂} (hg : Subgroup.zpowers g = ⊤) (b : ℕ) :
    (b : ZMod n.totient.totient.totient) =
      u3LogMap hg₁ hg₂ hg₃ (u3KeyGen hg₁ hg₂ hg₃ g b).publicElement *
        (u3LogMap hg₁ hg₂ hg₃ g)⁻¹ := by
  obtain ⟨hunit, -⟩ := u3_generator_fixed_bases_char hg₁ hg₂ hg₃ hg
  dsimp only [u3KeyGen]
  rw [u3Pow_eq_pow, u3LogMap_pow, mul_assoc, ZMod.mul_inv_of_unit _ hunit, mul_one]

/-! ### 3. Concrete Tower Modulo `81` (`3 ^ 4`) and Fixed-Base Counterexample -/

private lemma isPrimitiveRootUnit_of_pow_eq_one {m : ℕ} [NeZero m] (g : (ZMod m)ˣ)
    (hpow : g ^ m.totient = 1)
    (hne : ∀ d : Fin m.totient, d.1 ∣ m.totient → g ^ d.1 ≠ 1) :
    ZMod.IsPrimitiveRootUnit m g := by
  rw [ZMod.isPrimitiveRootUnit_iff_orderOf_eq]
  have hdvd : orderOf g ∣ m.totient := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf g ≤ m.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) hdvd
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exact False.elim (hne ⟨orderOf g, h⟩ hdvd (pow_orderOf_eq_one g))

/-- The unit `2` in `(ZMod 81)ˣ`. -/
def ex2G1 : (ZMod 81)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

/-- The unit `5` in `(ZMod (81).totient)ˣ`. -/
def ex2G2 : (ZMod (81).totient)ˣ :=
  ZMod.unitOfCoprime 5 (by decide)

/-- The unit `5` in `(ZMod (81).totient.totient)ˣ`. -/
def ex2G3 : (ZMod (81).totient.totient)ˣ :=
  ZMod.unitOfCoprime 5 (by decide)

/-- Proof that `ex2G1` (`2`) is a primitive root unit modulo `81`. -/
theorem ex2HG1 : ZMod.IsPrimitiveRootUnit 81 ex2G1 :=
  isPrimitiveRootUnit_of_pow_eq_one ex2G1 (by decide) (by decide)

/-- Proof that `ex2G2` (`5`) is a primitive root unit modulo `(81).totient = 54`. -/
theorem ex2HG2 : ZMod.IsPrimitiveRootUnit (81).totient ex2G2 :=
  isPrimitiveRootUnit_of_pow_eq_one ex2G2 (by decide) (by decide)

/-- Proof that `ex2G3` (`5`) is a primitive root unit modulo `(81).totient.totient = 18`. -/
theorem ex2HG3 : ZMod.IsPrimitiveRootUnit (81).totient.totient ex2G3 :=
  isPrimitiveRootUnit_of_pow_eq_one ex2G3 (by decide) (by decide)

/-- The element of `ZMod.ThirdUnits ex2HG1 ex2HG2` with residue `32` modulo `81`. -/
def ex2ThirtyTwo : ZMod.ThirdUnits ex2HG1 ex2HG2 :=
  let u := ZMod.unitOfCoprime 32 (by decide)
  have hpow : u = ex2G1 ^ ((ex2G2 ^ 1 : (ZMod (81).totient)ˣ) : ZMod (81).totient).val := by
    decide
  have hfst : ZMod.IsPrimitiveRootUnit 81 u :=
    hpow ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG1 _).mpr (ZMod.val_coe_unit_coprime _)
  have hdlog : ZMod.dlogUnit ex2HG1 hfst = ex2G2 ^ 1 :=
    Units.ext (by rw [ZMod.coe_dlogUnit, hpow, ZMod.unitDlog_pow_generator, ZMod.natCast_zmod_val])
  ⟨u, hfst, hdlog ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG2 1).mpr (by decide)⟩

/-- The element of `ZMod.ThirdUnits ex2HG1 ex2HG2` with residue `50` modulo `81`. -/
def ex2Fifty : ZMod.ThirdUnits ex2HG1 ex2HG2 :=
  let u := ZMod.unitOfCoprime 50 (by decide)
  have hpow : u = ex2G1 ^ ((ex2G2 ^ 5 : (ZMod (81).totient)ˣ) : ZMod (81).totient).val := by
    decide
  have hfst : ZMod.IsPrimitiveRootUnit 81 u :=
    hpow ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG1 _).mpr (ZMod.val_coe_unit_coprime _)
  have hdlog : ZMod.dlogUnit ex2HG1 hfst = ex2G2 ^ 5 :=
    Units.ext (by rw [ZMod.coe_dlogUnit, hpow, ZMod.unitDlog_pow_generator, ZMod.natCast_zmod_val])
  ⟨u, hfst, hdlog ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG2 5).mpr (by decide)⟩

/-- The element of `ZMod.ThirdUnits ex2HG1 ex2HG2` with residue `59` modulo `81`. -/
def ex2FiftyNine : ZMod.ThirdUnits ex2HG1 ex2HG2 :=
  let u := ZMod.unitOfCoprime 59 (by decide)
  have hpow : u = ex2G1 ^ ((ex2G2 ^ 7 : (ZMod (81).totient)ˣ) : ZMod (81).totient).val := by
    decide
  have hfst : ZMod.IsPrimitiveRootUnit 81 u :=
    hpow ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG1 _).mpr (ZMod.val_coe_unit_coprime _)
  have hdlog : ZMod.dlogUnit ex2HG1 hfst = ex2G2 ^ 7 :=
    Units.ext (by rw [ZMod.coe_dlogUnit, hpow, ZMod.unitDlog_pow_generator, ZMod.natCast_zmod_val])
  ⟨u, hfst, hdlog ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG2 7).mpr (by decide)⟩

/-- The element of `ZMod.ThirdUnits ex2HG1 ex2HG2` with residue `23` modulo `81`. -/
def ex2TwentyThree : ZMod.ThirdUnits ex2HG1 ex2HG2 :=
  let u := ZMod.unitOfCoprime 23 (by decide)
  have hpow : u = ex2G1 ^ ((ex2G2 ^ 17 : (ZMod (81).totient)ˣ) : ZMod (81).totient).val := by
    decide
  have hfst : ZMod.IsPrimitiveRootUnit 81 u :=
    hpow ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG1 _).mpr (ZMod.val_coe_unit_coprime _)
  have hdlog : ZMod.dlogUnit ex2HG1 hfst = ex2G2 ^ 17 :=
    Units.ext (by rw [ZMod.coe_dlogUnit, hpow, ZMod.unitDlog_pow_generator, ZMod.natCast_zmod_val])
  ⟨u, hfst, hdlog ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG2 17).mpr (by decide)⟩

/-- The element of `ZMod.ThirdUnits ex2HG1 ex2HG2` with residue `5` modulo `81`. -/
def ex2Five : ZMod.ThirdUnits ex2HG1 ex2HG2 :=
  let u := ZMod.unitOfCoprime 5 (by decide)
  have hpow : u = ex2G1 ^ ((ex2G2 ^ 13 : (ZMod (81).totient)ˣ) : ZMod (81).totient).val := by
    decide
  have hfst : ZMod.IsPrimitiveRootUnit 81 u :=
    hpow ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG1 _).mpr (ZMod.val_coe_unit_coprime _)
  have hdlog : ZMod.dlogUnit ex2HG1 hfst = ex2G2 ^ 13 :=
    Units.ext (by rw [ZMod.coe_dlogUnit, hpow, ZMod.unitDlog_pow_generator, ZMod.natCast_zmod_val])
  ⟨u, hfst, hdlog ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG2 13).mpr (by decide)⟩

/-- The element of `ZMod.ThirdUnits ex2HG1 ex2HG2` with residue `77` modulo `81`. -/
def ex2SeventySeven : ZMod.ThirdUnits ex2HG1 ex2HG2 :=
  let u := ZMod.unitOfCoprime 77 (by decide)
  have hpow : u = ex2G1 ^ ((ex2G2 ^ 11 : (ZMod (81).totient)ˣ) : ZMod (81).totient).val := by
    decide
  have hfst : ZMod.IsPrimitiveRootUnit 81 u :=
    hpow ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG1 _).mpr (ZMod.val_coe_unit_coprime _)
  have hdlog : ZMod.dlogUnit ex2HG1 hfst = ex2G2 ^ 11 :=
    Units.ext (by rw [ZMod.coe_dlogUnit, hpow, ZMod.unitDlog_pow_generator, ZMod.natCast_zmod_val])
  ⟨u, hfst, hdlog ▸ (ZMod.isPrimitiveRootUnit_pow_iff ex2HG2 11).mpr (by decide)⟩

/-- The coercion of `ex2ThirtyTwo` to `ZMod 81` equals `32`. -/
@[simp]
theorem ex2ThirtyTwo_coe : (ex2ThirtyTwo : ZMod 81) = 32 :=
  rfl

/-- The coercion of `ex2Fifty` to `ZMod 81` equals `50`. -/
@[simp]
theorem ex2Fifty_coe : (ex2Fifty : ZMod 81) = 50 :=
  rfl

/-- The coercion of `ex2FiftyNine` to `ZMod 81` equals `59`. -/
@[simp]
theorem ex2FiftyNine_coe : (ex2FiftyNine : ZMod 81) = 59 :=
  rfl

/-- The coercion of `ex2TwentyThree` to `ZMod 81` equals `23`. -/
@[simp]
theorem ex2TwentyThree_coe : (ex2TwentyThree : ZMod 81) = 23 :=
  rfl

/-- The coercion of `ex2Five` to `ZMod 81` equals `5`. -/
@[simp]
theorem ex2Five_coe : (ex2Five : ZMod 81) = 5 :=
  rfl

/-- The coercion of `ex2SeventySeven` to `ZMod 81` equals `77`. -/
@[simp]
theorem ex2SeventySeven_coe : (ex2SeventySeven : ZMod 81) = 77 :=
  rfl

private lemma ex2_u3LogMap_eq (x : ZMod.ThirdUnits ex2HG1 ex2HG2)
    (k : ZMod (81).totient.totient.totient)
    (hx : (x : ZMod 81) =
      ((ex2G1 ^ ((ex2G2 ^ ((ex2G3 ^ k.val : (ZMod (81).totient.totient)ˣ) :
        ZMod (81).totient.totient).val : (ZMod (81).totient)ˣ) :
        ZMod (81).totient).val : (ZMod 81)ˣ) : ZMod 81)) :
    u3LogMap ex2HG1 ex2HG2 ex2HG3 x = k := by
  have hsymm : x = (u3Isomorphism ex2HG1 ex2HG2 ex2HG3).symm (Multiplicative.ofAdd k) := by
    ext
    rw [u3Isomorphism_symm_apply]
    exact hx
  rw [hsymm, u3LogMap_def, u3Isomorphism_def, ZMod.thirdDlog_def,
    (ZMod.thirdUnitsEquivZMod ex2HG1 ex2HG2 ex2HG3).apply_symm_apply, toAdd_ofAdd]

/-- Discrete logarithm table in `ZMod 6` for the six elements of `ZMod.ThirdUnits ex2HG1 ex2HG2`:
`32 ↦ 0`, `50 ↦ 1`, `59 ↦ 2`, `23 ↦ 3`, `5 ↦ 4`, and `77 ↦ 5`. -/
theorem example_two_table :
    u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2ThirtyTwo = 0 ∧
      u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2Fifty = 1 ∧
      u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2FiftyNine = 2 ∧
      u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2TwentyThree = 3 ∧
      u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2Five = 4 ∧
      u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2SeventySeven = 5 :=
  ⟨ex2_u3LogMap_eq ex2ThirtyTwo 0 (by decide),
   ex2_u3LogMap_eq ex2Fifty 1 (by decide),
   ex2_u3LogMap_eq ex2FiftyNine 2 (by decide),
   ex2_u3LogMap_eq ex2TwentyThree 3 (by decide),
   ex2_u3LogMap_eq ex2Five 4 (by decide),
   ex2_u3LogMap_eq ex2SeventySeven 5 (by decide)⟩

/-- Exhaustive enumeration of `ZMod.ThirdUnits ex2HG1 ex2HG2`: every element equals
`ex2ThirtyTwo`, `ex2Fifty`, `ex2FiftyNine`, `ex2TwentyThree`, `ex2Five`, or `ex2SeventySeven`. -/
theorem example_two_elements (x : ZMod.ThirdUnits ex2HG1 ex2HG2) :
    x = ex2ThirtyTwo ∨ x = ex2Fifty ∨ x = ex2FiftyNine ∨
      x = ex2TwentyThree ∨ x = ex2Five ∨ x = ex2SeventySeven := by
  have hk : ∀ k : ZMod 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
  rcases example_two_table with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases hk (u3LogMap ex2HG1 ex2HG2 ex2HG3 x) with h | h | h | h | h | h
  · exact Or.inl (u3LogMap_injective ex2HG1 ex2HG2 ex2HG3 (h.trans h0.symm))
  · exact Or.inr (Or.inl (u3LogMap_injective ex2HG1 ex2HG2 ex2HG3 (h.trans h1.symm)))
  · exact Or.inr (Or.inr (Or.inl (u3LogMap_injective ex2HG1 ex2HG2 ex2HG3 (h.trans h2.symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (u3LogMap_injective ex2HG1 ex2HG2 ex2HG3 (h.trans h3.symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (u3LogMap_injective ex2HG1 ex2HG2 ex2HG3 (h.trans h4.symm))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (u3LogMap_injective ex2HG1 ex2HG2 ex2HG3 (h.trans h5.symm))))))

/-- Worked ElGamal cryptosystem instance over `ZMod.ThirdUnits ex2HG1 ex2HG2`:
`ex2Fifty` generates `ZMod.ThirdUnits ex2HG1 ex2HG2`, private key `4` gives public key `(50, 5)`,
encrypting message `77` with ephemeral exponent `2` gives ciphertext `(59, 50)`, and decrypting
with private key `4` recovers `77`. -/
theorem example_two_elgamal :
    Subgroup.zpowers ex2Fifty = ⊤ ∧
      u3KeyGen ex2HG1 ex2HG2 ex2HG3 ex2Fifty 4 = ⟨ex2Fifty, ex2Five⟩ ∧
      u3Encrypt ex2HG1 ex2HG2 ex2HG3 ⟨ex2Fifty, ex2Five⟩ ex2SeventySeven 2 =
        ⟨ex2FiftyNine, ex2Fifty⟩ ∧
      u3Decrypt ex2HG1 ex2HG2 ex2HG3 4 ⟨ex2FiftyNine, ex2Fifty⟩ = ex2SeventySeven := by
  rcases example_two_table with ⟨-, h50, h59, -, h5, h77⟩
  have hgen : ex2Fifty = u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3 :=
    u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
      (h50.trans (u3LogMap_u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3).symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hgen]
    exact u3_generator_of_bases ex2HG1 ex2HG2 ex2HG3
  · refine U3PublicKey.ext rfl ?_
    apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
    dsimp only [u3KeyGen]
    rw [u3Pow_eq_pow, u3LogMap_pow, h50, h5]
    decide
  · refine U3Ciphertext.ext ?_ ?_
    · apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
      dsimp only [u3Encrypt]
      rw [u3Pow_eq_pow, u3LogMap_pow, h50, h59]
      decide
    · apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
      dsimp only [u3Encrypt]
      rw [u3Otimes_eq_mul, u3Pow_eq_pow, u3LogMap_mul, u3LogMap_pow, h77, h5, h50]
      decide
  · apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
    dsimp only [u3Decrypt]
    rw [u3Otimes_eq_mul, u3Pow_eq_pow, u3LogMap_mul, u3LogMap_inv, u3LogMap_pow, h50, h59, h77]
    decide

/-- Comparison between `u3Oplus` and `u3Otimes` on `ex2ThirtyTwo`:
`u3Oplus ex2HG1 ex2ThirtyTwo ex2ThirtyTwo` has residue `20` modulo `81`, whereas
`u3Otimes ex2HG1 ex2HG2 ex2HG3 ex2ThirtyTwo ex2ThirtyTwo = ex2ThirtyTwo`. -/
theorem example_two_oplus_vs_otimes :
    (u3Oplus ex2HG1 ex2ThirtyTwo ex2ThirtyTwo : ZMod 81) = 20 ∧
      u3Otimes ex2HG1 ex2HG2 ex2HG3 ex2ThirtyTwo ex2ThirtyTwo = ex2ThirtyTwo := by
  refine ⟨?_, ?_⟩
  · have h32 : ex2ThirtyTwo.val = ex2G1 ^ 5 := by
      ext
      decide
    have hdlog : ZMod.unitDlog ex2HG1 ex2ThirtyTwo.val = 5 := by
      rw [h32, ZMod.unitDlog_pow_generator]
      rfl
    rw [u3Oplus_eq_pow_unitDlog, hdlog]
    have hval : ((5 : ZMod (81).totient).val) = 5 := by decide
    rw [hval]
    change ((ex2ThirtyTwo.val ^ 5 : (ZMod 81)ˣ) : ZMod 81) = 20
    rw [Units.val_pow_eq_pow_val, ex2ThirtyTwo_coe]
    decide
  · apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
    rw [u3Otimes_eq_mul, u3LogMap_mul, example_two_table.1, add_zero]

/-- Non-closure of `ZMod.ThirdUnits ex2HG1 ex2HG2` under `u3Oplus`: the element
`u3Oplus ex2HG1 ex2ThirtyTwo ex2ThirtyTwo` (which reduces to `20` modulo `81`) does not arise
as the underlying unit of any element of `ZMod.ThirdUnits ex2HG1 ex2HG2`. -/
theorem ex2_oplus_not_mem_thirdUnits :
    ¬ ∃ z : ZMod.ThirdUnits ex2HG1 ex2HG2,
      z.val = u3Oplus ex2HG1 ex2ThirtyTwo ex2ThirtyTwo := by
  rintro ⟨z, hz⟩
  have hcoe : (z : ZMod 81) = 20 := by
    calc
      (z : ZMod 81) = (z.val : ZMod 81) := rfl
      _ = (u3Oplus ex2HG1 ex2ThirtyTwo ex2ThirtyTwo : ZMod 81) := by rw [hz]
      _ = 20 := example_two_oplus_vs_otimes.1
  rcases example_two_elements z with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [ex2ThirtyTwo_coe] at hcoe
    exact absurd hcoe (by decide)
  · rw [ex2Fifty_coe] at hcoe
    exact absurd hcoe (by decide)
  · rw [ex2FiftyNine_coe] at hcoe
    exact absurd hcoe (by decide)
  · rw [ex2TwentyThree_coe] at hcoe
    exact absurd hcoe (by decide)
  · rw [ex2Five_coe] at hcoe
    exact absurd hcoe (by decide)
  · rw [ex2SeventySeven_coe] at hcoe
    exact absurd hcoe (by decide)

/-- Fixed-base counterexample at `n = 81`: relative to the fixed primitive root units `ex2G1 = 2`,
`ex2G2 = 5`, and `ex2G3 = 5`, `ex2SeventySeven` generates `ZMod.ThirdUnits ex2HG1 ex2HG2`, yet
`u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2SeventySeven = 5 ≠ 1` and
`ex2SeventySeven ≠ u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3`, with
`ex2SeventySeven = u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3 ^ 5`. -/
theorem theorem_two_fixed_bases_counterexample_n81 :
    Subgroup.zpowers ex2SeventySeven = ⊤ ∧
      u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2SeventySeven ≠ 1 ∧
      ex2SeventySeven ≠ u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3 ∧
      ex2SeventySeven = u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3 ^ 5 := by
  have h77 : u3LogMap ex2HG1 ex2HG2 ex2HG3 ex2SeventySeven = 5 :=
    example_two_table.2.2.2.2.2
  have hpow : ex2SeventySeven = u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3 ^ 5 := by
    apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
    rw [h77, u3LogMap_pow, u3LogMap_u3GeneratorFromBases]
    decide
  have hgen : Subgroup.zpowers ex2SeventySeven = ⊤ := by
    have hinv : u3GeneratorFromBases ex2HG1 ex2HG2 ex2HG3 = ex2SeventySeven ^ 5 := by
      apply u3LogMap_injective ex2HG1 ex2HG2 ex2HG3
      rw [u3LogMap_u3GeneratorFromBases, u3LogMap_pow, h77]
      decide
    rw [← top_le_iff, ← u3_generator_of_bases ex2HG1 ex2HG2 ex2HG3, Subgroup.zpowers_le]
    exact ⟨5, hinv.symm⟩
  refine ⟨hgen, ?_, ?_, hpow⟩
  · rw [h77]
    decide
  · intro heq
    have h1 : (5 : ZMod (81).totient.totient.totient) = 1 := by
      rw [← h77, heq, u3LogMap_u3GeneratorFromBases]
    exact absurd h1 (by decide)

end Papers.arxiv_2504_15202

end
