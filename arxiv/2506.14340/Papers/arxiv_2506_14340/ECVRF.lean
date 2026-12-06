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

public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Mathlib.Algebra.Module.ZMod
public import Papers.arxiv_2506_14340.Defs

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-!
# ECVRF Completeness, Chaum–Pedersen Bridge, and Unique Provability (`arXiv:2506.14340`)

This module proves the core correctness and security properties of the Elliptic Curve Verifiable
Random Function (ECVRF) presented in Section 3.1 (Eqs. 4–11, `main.tex:181-229`) and the VRF
security properties stated in Section 2 (`main.tex:143`) of Njoku et al. (`arXiv:2506.14340`):

* **Verification Completeness** (`ecvrf_recompute_honest`, `ecvrf_verify_complete`): honest ECVRF
  proofs reconstruct the exact commitments `(R_B, R_P) = (B^r, P^r)` and always pass Eq. (11).
* **Nonzero Secret-Key Bijectivity** (`ecvrf_eval_bijective`, `ecvrf_publicKey_ne_one`): for
  `x ∈ (ZMod q)ˣ` (matching `x ∈ Z_q \ {0}` at `main.tex:183`), `P ↦ P^x` is a group automorphism
  and `B^x ≠ 1`, whereas `x = 0` collapses all outputs to `1`.
* **Chaum–Pedersen $\Sigma$-Protocol Bridge** (`ecvrfVerifyCommitments_iff_chaumPedersen`,
  `ecvrf_chaumPedersen_complete`, `ecvrf_chaumPedersen_specialSoundness`,
  `ecvrf_chaumPedersen_specialHVZK`): 1:1 equivalence of Eq. (10) with
  `Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen` on `Additive G`, inheriting completeness,
  special soundness, and special honest-verifier zero knowledge.
* **Unique Provability & Random-Oracle Soundness** (`ecvrf_unique_bad_challenge`,
  `ecvrf_output_unique_of_two_transcripts`, `ecvrf_single_query_forgery_prob_le`,
  `ecvrf_ro_vrfFamily_domainRangeCorrect`, `ecvrf_ro_vrfFamily_uniqueProvability`,
  `ecvrf_q_query_forgery_negligible`): in any cyclic group of prime order `q`, a false output
  `Z ≠ P^x` admits at most one accepting challenge per commitment pair `(R_B, R_P)`, yielding
  single-query forgery probability `≤ 1 / |H|`, exact Domain-Range Correctness and Unique
  Provability (`main.tex:143`) for `ecvrfROVRFFamily`, and negligible `Q`-query forgery advantage.
* **Non-Degenerate Prime-Order Family Witness** (`ecvrf_concrete_prime_family_witness`): an
  unconditional concrete family of prime-order groups `Multiplicative (ZMod (q n))` with
  `2 ^ n ≤ q n` inhabiting `ecvrfROVRFFamily` and satisfying both `DomainRangeCorrect` and
  `UniqueProvability`.
-/

public section

namespace Papers.arxiv_2506_14340

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open scoped NNReal ENNReal

/-! ### Completeness and Nonzero-Key Bijectivity (Eqs. 4–11) -/

section Completeness

variable {q : ℕ} {G H α : Type*} [CommGroup G]

/-- **Honest Commitment Reconstruction** (Section 3.1, Eqs. 6–10, `main.tex:198-223`):
for `X = B ^ x`, `Z = P ^ x`, and `s = r + x · ι(c)`, the verifier's recomputed points
`R_B = B ^ s X ^ (-ι(c))` and `R_P = P ^ s Z ^ (-ι(c))` equal `B ^ r` and `P ^ r`. -/
theorem ecvrf_recompute_honest [NeZero q] {B P : G} (hBq : B ^ q = 1) (hPq : P ^ q = 1)
    (ι : H ↪ ZMod q) (x : (ZMod q)ˣ) (r : ZMod q) (c : H) :
    ecvrfVerifyCommitments B P (ecvrfPublicKey B x) (ecvrfPow P (x : ZMod q))
      (ecvrfPow B r) (ecvrfPow P r) ι c (r + (x : ZMod q) * ι c) := by
  rw [ecvrfVerifyCommitments_iff, ecvrfRecomputeRB_eq, ecvrfRecomputeRP_eq, ecvrfPublicKey_eq_pow]
  constructor
  · rw [ecvrfPow_add hBq, ecvrfPow_mul hBq, mul_inv_cancel_right]
  · rw [ecvrfPow_add hPq, ecvrfPow_mul hPq, mul_inv_cancel_right]

/-- **ECVRF Verification Completeness** (Section 3.1, Eqs. 4–11, `main.tex:183-229`):
every proof `π = ecvrfProve B htc hash ι x r a` passes `ecvrfVerify` under `X = B ^ x`. -/
theorem ecvrf_verify_complete [NeZero q] (hg : ∀ g : G, g ^ q = 1)
    (B : G) (htc : G → α → G) (hash : G → G → G → G → H) (ι : H ↪ ZMod q)
    (x : (ZMod q)ˣ) (r : ZMod q) (a : α) :
    ecvrfVerify B htc hash ι (ecvrfPublicKey B x) a
      (ecvrfProve B htc hash ι x r a) := by
  rw [ecvrfVerify_iff]
  simp only [ecvrfProve_output, ecvrfProve_challenge, ecvrfProve_response]
  have hrec := ecvrf_recompute_honest (hg B) (hg (htc (ecvrfPublicKey B x) a)) ι x r
    (hash (htc (ecvrfPublicKey B x) a) (ecvrfPow (htc (ecvrfPublicKey B x) a) (x : ZMod q))
      (ecvrfPow B r) (ecvrfPow (htc (ecvrfPublicKey B x) a) r))
  rw [ecvrfVerifyCommitments_iff] at hrec
  rw [hrec.1, hrec.2]

/-- **Nonzero Key Automorphism Property** (explaining `x ∈ Z_q \ {0}` in Eq. 4, `main.tex:183`):
for any unit `x : (ZMod q)ˣ` in a group of prime exponent `q`, the evaluation map `P ↦ P ^ x` is
a bijection on `G` with inverse `Z ↦ Z ^ (x⁻¹)`. -/
theorem ecvrf_eval_bijective [Fact q.Prime] (hg : ∀ g : G, g ^ q = 1) (x : (ZMod q)ˣ) :
    Function.Bijective (fun P : G => ecvrfPow P (x : ZMod q)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun Z => ecvrfPow Z ((x⁻¹ : (ZMod q)ˣ) : ZMod q),
    ?_, ?_⟩
  · intro P
    dsimp only
    rw [ecvrfPow_mul (hg P), ← Units.val_mul, mul_inv_cancel, Units.val_one, ecvrfPow_one_exp]
  · intro Z
    dsimp only
    rw [ecvrfPow_mul (hg Z), ← Units.val_mul, inv_mul_cancel, Units.val_one, ecvrfPow_one_exp]

/-- For a nonzero secret key `x ∈ (ZMod q)ˣ` and non-identity base `B ≠ 1` in a group of prime
exponent `q`, the public key `X = B ^ x` is never the identity element. -/
theorem ecvrf_publicKey_ne_one [Fact q.Prime] {B : G} (hBq : B ^ q = 1) (hB : B ≠ 1)
    (x : (ZMod q)ˣ) : ecvrfPublicKey B x ≠ 1 := by
  rw [ecvrfPublicKey_eq_pow]
  intro h
  have hx0 : (x : ZMod q) = 0 := ecvrfPow_injective hBq hB (h.trans (ecvrfPow_zero B).symm)
  exact x.ne_zero hx0

end Completeness

/-! ### 1:1 Bridge to `CslibFrontier` Chaum–Pedersen $\Sigma$-Protocol -/

section ChaumPedersenBridge

variable {q : ℕ} [NeZero q] {G H : Type} [CommGroup G]

/-- Additive `ZMod q`-module structure on `Additive G` induced by the group exponent `g ^ q = 1`.
Used explicitly (never as a global orphan instance) to bridge multiplicative ECVRF equations
(Eqs. 4–11) into `CslibFrontier`'s additive Chaum–Pedersen $\Sigma$-protocol. -/
@[instance_reducible]
def additiveZModModule (hg : ∀ g : G, g ^ q = 1) : Module (ZMod q) (Additive G) :=
  AddCommGroup.zmodModule fun a => by
    change Additive.ofMul ((Additive.toMul a) ^ q) = Additive.ofMul 1
    rw [hg]

private lemma additive_zmod_smul_eq (hg : ∀ g : G, g ^ q = 1) (x : ZMod q) (g : G) :
    let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
    x • Additive.ofMul g = Additive.ofMul (ecvrfPow g x) := by
  dsimp only
  let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
  have hcast : x = ((x.val : ℕ) : ZMod q) := (ZMod.natCast_zmod_val x).symm
  conv_lhs => rw [hcast, Nat.cast_smul_eq_nsmul]
  change Additive.ofMul (g ^ x.val) = Additive.ofMul (ecvrfPow g x)
  rw [← ecvrfPow_natCast (hg g) x.val, ZMod.natCast_zmod_val]

/-- **Exact Bridge to `CslibFrontier` Chaum–Pedersen $\Sigma$-Protocol**: under the canonical
`ZMod q`-module on `Additive G`, ECVRF Eq. (10) (`ecvrfVerifyCommitments`) is logically equivalent
to `Cslib.Crypto.Protocols.SigmaProtocol.chaumPedersen` acceptance. -/
theorem ecvrfVerifyCommitments_iff_chaumPedersen [DecidableEq G] (hg : ∀ g : G, g ^ q = 1)
    (B P X Z RB RP : G) (ι : H ↪ ZMod q) (c : H) (s : ZMod q) :
    let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
    ecvrfVerifyCommitments B P X Z RB RP ι c s ↔
      (chaumPedersen ι (Additive.ofMul B)).Accepts
        (Additive.ofMul P, Additive.ofMul X, Additive.ofMul Z)
        (Additive.ofMul RB, Additive.ofMul RP) c s := by
  dsimp only
  let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
  rw [ecvrfVerifyCommitments_iff, ecvrfRecomputeRB_eq, ecvrfRecomputeRP_eq,
    chaumPedersen_accepts_iff]
  simp only [additive_zmod_smul_eq hg]
  constructor
  · rintro ⟨hB, hP⟩
    constructor
    · change Additive.ofMul (ecvrfPow B s) = Additive.ofMul (RB * ecvrfPow X (ι c))
      rw [← hB, inv_mul_cancel_right]
    · change Additive.ofMul (ecvrfPow P s) = Additive.ofMul (RP * ecvrfPow Z (ι c))
      rw [← hP, inv_mul_cancel_right]
  · rintro ⟨hB, hP⟩
    have hB' : ecvrfPow B s = RB * ecvrfPow X (ι c) := Additive.ofMul.injective hB
    have hP' : ecvrfPow P s = RP * ecvrfPow Z (ι c) := Additive.ofMul.injective hP
    constructor
    · rw [hB', mul_inv_cancel_right]
    · rw [hP', mul_inv_cancel_right]

/-- **Completeness via `CslibFrontier.chaumPedersen_complete`**: honest ECVRF triples
`(P, B^x, P^x)` are accepted by the Chaum–Pedersen $\Sigma$-protocol on `Additive G`. -/
theorem ecvrf_chaumPedersen_complete [DecidableEq G] (hg : ∀ g : G, g ^ q = 1)
    (ι : H ↪ ZMod q) (B : G) :
    let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
    (chaumPedersen ι (Additive.ofMul B)).Complete
      fun x (u, v, w) =>
        x • Additive.ofMul B = v ∧ x • u = w := by
  let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
  exact chaumPedersen_complete

/-- **Special Soundness via `CslibFrontier.chaumPedersen_specialSoundness`**: when `q` is prime,
the Chaum–Pedersen extractor recovers the secret exponent `x` from two distinct-challenge
accepting transcripts for `(P, X, Z)`. -/
theorem ecvrf_chaumPedersen_specialSoundness [DecidableEq G] [Fact q.Prime]
    (hg : ∀ g : G, g ^ q = 1) (ι : H ↪ ZMod q) (B : G) :
    let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
    (chaumPedersen ι (Additive.ofMul B)).SpecialSoundness
      (fun x (u, v, w) => x • Additive.ofMul B = v ∧ x • u = w)
      (linearExtract ι) := by
  let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
  exact chaumPedersen_specialSoundness

/-- **Special Honest-Verifier Zero Knowledge via `CslibFrontier.chaumPedersen_specialHVZK`**:
with a uniform nonce `r ∈ ZMod q`, ECVRF Chaum–Pedersen proof transcripts are perfectly
simulatable without the secret key `x`. -/
theorem ecvrf_chaumPedersen_specialHVZK [DecidableEq G] (hg : ∀ g : G, g ^ q = 1)
    (ι : H ↪ ZMod q) (B : G) :
    let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
    (chaumPedersen ι (Additive.ofMul B)).SpecialHVZK
      (fun x (u, v, w) => x • Additive.ofMul B = v ∧ x • u = w)
      (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod q) (Additive G)
        (Additive.ofMul B)).prod
        (LinearMap.toSpanSingleton (ZMod q) (Additive G) s.1)) Prod.snd ι) := by
  let _ : Module (ZMod q) (Additive G) := additiveZModModule hg
  exact chaumPedersen_specialHVZK

end ChaumPedersenBridge

/-! ### Unique Provability and Random-Oracle Soundness (Section 2, `main.tex:143`) -/

section UniqueProvability

variable {q : ℕ} [Fact q.Prime] {G H : Type*} [CommGroup G] [Fintype G]

/-- **At-Most-One Bad Challenge Lemma**: in a group `G` of prime order `q` generated by `B ≠ 1`,
suppose `X = B ^ x` and `Z ≠ P ^ x` is any false VRF output. Then for any commitment pair
`(R_B, R_P)`, there is at most one challenge `c : H` admitting a valid response `s : ZMod q`
satisfying Eq. (10). -/
theorem ecvrf_unique_bad_challenge (hcard : Fintype.card G = q) {B : G} (hB : B ≠ 1)
    (P : G) (x : ZMod q) {Z : G} (hZ : Z ≠ ecvrfPow P x)
    (RB RP : G) (ι : H ↪ ZMod q) {c₁ c₂ : H} {s₁ s₂ : ZMod q}
    (h₁ : ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c₁ s₁)
    (h₂ : ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c₂ s₂) :
    c₁ = c₂ := by
  have hg : ∀ g : G, g ^ q = 1 := fun g => hcard ▸ pow_card_eq_one (x := g)
  have hbij := ecvrfPow_bijective hcard hB
  obtain ⟨a, ha⟩ := hbij.2 P
  obtain ⟨b, hb⟩ := hbij.2 Z
  rw [ecvrfVerifyCommitments_iff, ecvrfRecomputeRB_eq, ecvrfRecomputeRP_eq] at h₁ h₂
  -- Step 1: Equate the two B-commitment equations in the exponent.
  have hB1 : ecvrfPow B (s₁ - x * ι c₁) = RB := by
    rw [ecvrfPow_sub (hg B), ← ecvrfPow_mul (hg B), h₁.1]
  have hB2 : ecvrfPow B (s₂ - x * ι c₂) = RB := by
    rw [ecvrfPow_sub (hg B), ← ecvrfPow_mul (hg B), h₂.1]
  have heqB : s₁ - x * ι c₁ = s₂ - x * ι c₂ := hbij.1 (hB1.trans hB2.symm)
  -- Step 2: Equate the two P-commitment equations in the exponent.
  have hP1 : ecvrfPow B (a * s₁ - b * ι c₁) = RP := by
    rw [ecvrfPow_sub (hg B), ← ecvrfPow_mul (hg B) a s₁, ← ecvrfPow_mul (hg B) b (ι c₁),
      ha, hb, h₁.2]
  have hP2 : ecvrfPow B (a * s₂ - b * ι c₂) = RP := by
    rw [ecvrfPow_sub (hg B), ← ecvrfPow_mul (hg B) a s₂, ← ecvrfPow_mul (hg B) b (ι c₂),
      ha, hb, h₂.2]
  have heqP : a * s₁ - b * ι c₁ = a * s₂ - b * ι c₂ := hbij.1 (hP1.trans hP2.symm)
  -- Step 3: Eliminate `s₁ - s₂` and use `a * x ≠ b` in the field `ZMod q`.
  have hprod : (a * x - b) * (ι c₁ - ι c₂) = 0 := by
    have hs : s₁ - s₂ = x * (ι c₁ - ι c₂) := by
      calc s₁ - s₂ = (s₁ - x * ι c₁) - (s₂ - x * ι c₂) + x * (ι c₁ - ι c₂) := by ring
        _ = x * (ι c₁ - ι c₂) := by rw [heqB, sub_self, zero_add]
    have hp : a * (s₁ - s₂) = b * (ι c₁ - ι c₂) := by
      calc a * (s₁ - s₂) = (a * s₁ - b * ι c₁) - (a * s₂ - b * ι c₂) +
            b * (ι c₁ - ι c₂) := by ring
        _ = b * (ι c₁ - ι c₂) := by rw [heqP, sub_self, zero_add]
    calc (a * x - b) * (ι c₁ - ι c₂) = a * (x * (ι c₁ - ι c₂)) - b * (ι c₁ - ι c₂) := by ring
      _ = a * (s₁ - s₂) - b * (ι c₁ - ι c₂) := by rw [← hs]
      _ = 0 := by rw [hp, sub_self]
  have hne : a * x - b ≠ 0 := by
    intro h0
    apply hZ
    have hax : b = a * x := (sub_eq_zero.mp h0).symm
    rw [← hb, hax, ← ecvrfPow_mul (hg B), ha]
  have hc0 : ι c₁ - ι c₂ = 0 := (mul_eq_zero.mp hprod).resolve_left hne
  exact ι.injective (sub_eq_zero.mp hc0)

/-- **Algebraic Two-Transcript Output Uniqueness**: if a candidate VRF output `Z` admits two
accepting Eq. (10) transcripts sharing `(R_B, R_P)` with distinct challenges `c₁ ≠ c₂`, then
`Z` must equal the unique honest value `P ^ x` where `X = B ^ x`. -/
theorem ecvrf_output_eq_of_two_transcripts (hcard : Fintype.card G = q) {B : G} (hB : B ≠ 1)
    (P : G) (x : ZMod q) (Z RB RP : G) (ι : H ↪ ZMod q)
    {c₁ c₂ : H} {s₁ s₂ : ZMod q} (hne : c₁ ≠ c₂)
    (h₁ : ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c₁ s₁)
    (h₂ : ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c₂ s₂) :
    Z = ecvrfPow P x := by
  by_contra hZ
  exact hne (ecvrf_unique_bad_challenge hcard hB P x hZ RB RP ι h₁ h₂)

/-- **Two-Transcript Unique Provability**: for any public key `X ∈ G` and input point `P ∈ G`,
any two outputs `Z₁, Z₂` each admitting a pair of distinct-challenge accepting Eq. (10)
transcripts must coincide (`Z₁ = Z₂`). -/
theorem ecvrf_output_unique_of_two_transcripts (hcard : Fintype.card G = q) {B : G} (hB : B ≠ 1)
    (X P Z₁ Z₂ RB₁ RP₁ RB₂ RP₂ : G) (ι : H ↪ ZMod q)
    {c₁ c₁' c₂ c₂' : H} {s₁ s₁' s₂ s₂' : ZMod q}
    (hne₁ : c₁ ≠ c₁') (hne₂ : c₂ ≠ c₂')
    (h₁ : ecvrfVerifyCommitments B P X Z₁ RB₁ RP₁ ι c₁ s₁)
    (h₁' : ecvrfVerifyCommitments B P X Z₁ RB₁ RP₁ ι c₁' s₁')
    (h₂ : ecvrfVerifyCommitments B P X Z₂ RB₂ RP₂ ι c₂ s₂)
    (h₂' : ecvrfVerifyCommitments B P X Z₂ RB₂ RP₂ ι c₂' s₂') :
    Z₁ = Z₂ := by
  obtain ⟨x, rfl⟩ := (ecvrfPow_bijective hcard hB).2 X
  have hz₁ := ecvrf_output_eq_of_two_transcripts hcard hB P x Z₁ RB₁ RP₁ ι hne₁ h₁ h₁'
  have hz₂ := ecvrf_output_eq_of_two_transcripts hcard hB P x Z₂ RB₂ RP₂ ι hne₂ h₂ h₂'
  exact hz₁.trans hz₂.symm

/-- **Single-Query Random-Oracle Forgery Bound**: for any false VRF output `Z ≠ P ^ x` and fixed
commitment pair `(R_B, R_P)`, under a uniformly random challenge `c ← Uniform(H)`, the
probability that there exists a valid response `s ∈ ZMod q` satisfying Eq. (10) is at most
`1 / |H|`. -/
theorem ecvrf_single_query_forgery_prob_le [Fintype H] [Nonempty H]
    (hcard : Fintype.card G = q) {B : G} (hB : B ≠ 1)
    (P : G) (x : ZMod q) {Z : G} (hZ : Z ≠ ecvrfPow P x)
    (RB RP : G) (ι : H ↪ ZMod q) :
    (PMF.uniformOfFintype H).toOuterMeasure
        {c : H | ∃ s : ZMod q, ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c s} ≤
      (Fintype.card H : ℝ≥0∞)⁻¹ := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hle1 : (Finset.univ.filter fun c : H =>
      c ∈ {c : H | ∃ s : ZMod q,
        ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c s}).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hc₁ hc₂
    obtain ⟨s₁, hs₁⟩ := hc₁
    obtain ⟨s₂, hs₂⟩ := hc₂
    exact ecvrf_unique_bad_challenge hcard hB P x hZ RB RP ι hs₁ hs₂
  calc ((Finset.univ.filter fun c : H =>
          c ∈ {c : H | ∃ s : ZMod q,
            ecvrfVerifyCommitments B P (ecvrfPow B x) Z RB RP ι c s}).card : ℝ≥0∞) *
        (Fintype.card H : ℝ≥0∞)⁻¹
      ≤ 1 * (Fintype.card H : ℝ≥0∞)⁻¹ := by
        gcongr
        exact_mod_cast hle1
    _ = (Fintype.card H : ℝ≥0∞)⁻¹ := one_mul _

end UniqueProvability

/-! ### Asymptotic ECVRF Family Satisfying Section 2 Security Properties -/

section AsymptoticECVRF

/-- Random-oracle ECVRF verification distribution for a fixed commitment pair `(R_B, R_P)`:
samples a uniform random-oracle challenge `c ← Uniform(H n)` and returns `true` iff some
response `s ∈ ZMod (q n)` satisfies Eq. (10). -/
noncomputable def ecvrfROVerify (P : ECVRFFamilyParams) (n : ℕ)
    (X : P.Group n) (a : P.Domain n) (Z : P.Group n) (comm : P.Group n × P.Group n) : PMF Bool :=
  let _ : NeZero (P.order n) := ⟨(P.prime_order n).ne_zero⟩
  let _ := P.commGroup n
  let _ := P.decidableEqGroup n
  let _ := P.fintypeChallenge n
  let _ := P.nonemptyChallenge n
  (PMF.uniformOfFintype (P.Challenge n)).map fun c =>
    decide (∃ s : ZMod (P.order n),
      ecvrfVerifyCommitments (P.generator n) (P.htc n X a) X Z comm.1 comm.2
        (P.challengeEmb n) c s)

/-- The `VRFFamily` induced by `P : ECVRFFamilyParams` under uniform key generation on
`(ZMod (order n))ˣ` and random-oracle verification `ecvrfROVerify`. -/
noncomputable def ecvrfROVRFFamily (P : ECVRFFamilyParams) : VRFFamily where
  PK := P.Group
  SK n := (ZMod (P.order n))ˣ
  Domain := P.Domain
  Range := P.Group
  Proof n := P.Group n × P.Group n
  validRange _ := Set.univ
  keyGen n := by
    let _ : Fact (P.order n).Prime := ⟨P.prime_order n⟩
    let _ := P.commGroup n
    exact (PMF.uniformOfFintype (ZMod (P.order n))ˣ).map fun x =>
      (ecvrfPublicKey (P.generator n) x, x)
  eval n x a := by
    let _ := P.commGroup n
    exact ecvrfEval (P.htc n) (ecvrfPublicKey (P.generator n) x) x a
  verify := ecvrfROVerify P

/-- **Honest Random-Oracle Verification Accepts with Probability 1**: for an honest output
`Z = P^x` and commitment `(B^r, P^r)`, `ecvrfROVerify` outputs `true` with probability `1`. -/
theorem ecvrfROVerify_honest_eq_one (P : ECVRFFamilyParams) (n : ℕ)
    (x : (ZMod (P.order n))ˣ) (r : ZMod (P.order n)) (a : P.Domain n) :
    let _ := P.commGroup n
    let X := ecvrfPublicKey (P.generator n) x
    let Hpt := P.htc n X a
    ecvrfROVerify P n X a (ecvrfPow Hpt (x : ZMod (P.order n)))
      (ecvrfPow (P.generator n) r, ecvrfPow Hpt r) true = 1 := by
  dsimp only
  unfold ecvrfROVerify
  let _ : Fact (P.order n).Prime := ⟨P.prime_order n⟩
  let _ : NeZero (P.order n) := ⟨(P.prime_order n).ne_zero⟩
  let _ := P.commGroup n
  let _ := P.decidableEqGroup n
  let _ := P.fintypeGroup n
  let _ := P.fintypeChallenge n
  let _ := P.nonemptyChallenge n
  have hg : ∀ g : P.Group n, g ^ P.order n = 1 := fun g =>
    P.card_eq n ▸ pow_card_eq_one (x := g)
  set X := ecvrfPublicKey (P.generator n) x
  set Hpt := P.htc n X a
  dsimp only
  have hconst : (fun c : P.Challenge n =>
      decide (∃ s : ZMod (P.order n),
        ecvrfVerifyCommitments (P.generator n) Hpt X (ecvrfPow Hpt (x : ZMod (P.order n)))
          (ecvrfPow (P.generator n) r) (ecvrfPow Hpt r) (P.challengeEmb n) c s)) =
      Function.const (P.Challenge n) true := by
    funext c
    simp only [Function.const_apply, decide_eq_true_eq]
    exact ⟨r + (x : ZMod (P.order n)) * P.challengeEmb n c,
      ecvrf_recompute_honest (hg (P.generator n)) (hg Hpt) (P.challengeEmb n) x r c⟩
  rw [hconst, PMF.map_const, PMF.pure_apply_self]

/-- **Domain-Range Correctness for ECVRF** (Section 2, `main.tex:143`): every honest ECVRF
evaluation lands in the group `G n` with probability `1` (failure probability `0`). -/
theorem ecvrf_ro_vrfFamily_domainRangeCorrect (P : ECVRFFamilyParams) :
    (ecvrfROVRFFamily P).DomainRangeCorrect :=
  (ecvrfROVRFFamily P).domainRangeCorrect_of_forall fun _ _ _ => Set.mem_univ _

/-- **Unique Provability for ECVRF in the Random-Oracle Model** (Section 2, `main.tex:143`):
for every public key family `pk`, input family `x`, distinct candidate values `v₁ ≠ v₂`, and
commitment proofs `π₁, π₂`, the joint verification probability is bounded by `1 / |H n| ≤ 1 / 2^n`
and is therefore `Cslib.Crypto.Negligible`. -/
theorem ecvrf_ro_vrfFamily_uniqueProvability (P : ECVRFFamilyParams) :
    (ecvrfROVRFFamily P).UniqueProvability := by
  rw [VRFFamily.uniqueProvability_iff]
  intro pk x v₁ v₂ hne π₁ π₂
  refine negligible_of_le (negligible_inv_two_pow_of_le (f := id) fun _ => le_rfl) fun n => ?_
  let _ : Fact (P.order n).Prime := ⟨P.prime_order n⟩
  let _ := P.commGroup n
  let _ := P.fintypeGroup n
  let _ := P.fintypeChallenge n
  let _ := P.nonemptyChallenge n
  have hbij := ecvrfPow_bijective (P.card_eq n) (P.generator_ne_one n)
  obtain ⟨sk, hsk⟩ := hbij.2 (pk n)
  have hprob_false : ∀ (Z : P.Group n) (comm : P.Group n × P.Group n),
      Z ≠ ecvrfPow (P.htc n (pk n) (x n)) sk →
      ecvrfROVerify P n (pk n) (x n) Z comm true ≤ (Fintype.card (P.Challenge n) : ℝ≥0∞)⁻¹ := by
    intro Z comm hZ
    have hmem : ecvrfROVerify P n (pk n) (x n) Z comm true =
        (PMF.uniformOfFintype (P.Challenge n)).toOuterMeasure
          {c : P.Challenge n | ∃ s : ZMod (P.order n),
            ecvrfVerifyCommitments (P.generator n) (P.htc n (pk n) (x n)) (pk n) Z
              comm.1 comm.2 (P.challengeEmb n) c s} := by
      unfold ecvrfROVerify
      dsimp only
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      congr 1
      ext c
      simp [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hmem, ← hsk]
    exact ecvrf_single_query_forgery_prob_le (P.card_eq n) (P.generator_ne_one n)
      (P.htc n (ecvrfPow (P.generator n) sk) (x n)) sk (hsk.symm ▸ hZ) comm.1 comm.2
      (P.challengeEmb n)
  have hle_enn : ecvrfROVerify P n (pk n) (x n) (v₁ n) (π₁ n) true *
      ecvrfROVerify P n (pk n) (x n) (v₂ n) (π₂ n) true ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    have hcard_inv : (Fintype.card (P.Challenge n) : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := by
      have hge : (2 : ℝ≥0∞) ^ n ≤ (Fintype.card (P.Challenge n) : ℝ≥0∞) := by
        exact_mod_cast P.challenge_card_ge n
      exact ENNReal.inv_le_inv.mpr hge
    by_cases hv₁ : v₁ n = ecvrfPow (P.htc n (pk n) (x n)) sk
    · have hv₂ : v₂ n ≠ ecvrfPow (P.htc n (pk n) (x n)) sk := fun h => hne n (hv₁.trans h.symm)
      calc ecvrfROVerify P n (pk n) (x n) (v₁ n) (π₁ n) true *
              ecvrfROVerify P n (pk n) (x n) (v₂ n) (π₂ n) true
          ≤ 1 * (Fintype.card (P.Challenge n) : ℝ≥0∞)⁻¹ :=
            mul_le_mul' (PMF.coe_le_one _ _) (hprob_false (v₂ n) (π₂ n) hv₂)
        _ = (Fintype.card (P.Challenge n) : ℝ≥0∞)⁻¹ := one_mul _
        _ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := hcard_inv
    · calc ecvrfROVerify P n (pk n) (x n) (v₁ n) (π₁ n) true *
              ecvrfROVerify P n (pk n) (x n) (v₂ n) (π₂ n) true
          ≤ (Fintype.card (P.Challenge n) : ℝ≥0∞)⁻¹ * 1 :=
            mul_le_mul' (hprob_false (v₁ n) (π₁ n) hv₁) (PMF.coe_le_one _ _)
        _ = (Fintype.card (P.Challenge n) : ℝ≥0∞)⁻¹ := mul_one _
        _ ≤ ((2 : ℝ≥0∞) ^ n)⁻¹ := hcard_inv
  have h2ne : ((2 : ℝ≥0∞) ^ n)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact pow_ne_zero n (by norm_num)
  have htoNN := ENNReal.toNNReal_mono h2ne hle_enn
  change (ecvrfROVerify P n (pk n) (x n) (v₁ n) (π₁ n) true *
      ecvrfROVerify P n (pk n) (x n) (v₂ n) (π₂ n) true).toNNReal ≤ (1 : ℝ≥0) / 2 ^ n
  rw [one_div]
  refine htoNN.trans_eq ?_
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

/-- **`Q`-Query Random-Oracle Forgery Bound**: for any polynomially bounded number of random-oracle
queries `Q n`, the union-bound forgery/uniqueness-violation probability `Q n / |H n|` for
`P : ECVRFFamilyParams` is `Cslib.Crypto.Negligible`. -/
theorem ecvrf_q_query_forgery_negligible (P : ECVRFFamilyParams) {Q : ℕ → ℕ}
    (hQ : PolynomiallyBounded Q) :
    Negligible fun n =>
      (Q n : ℝ≥0) / (@Fintype.card (P.Challenge n) (P.fintypeChallenge n) : ℝ≥0) := by
  have hbase : Negligible fun n => (Q n : ℝ≥0) * ((1 : ℝ≥0) / 2 ^ n) :=
    (negligible_inv_two_pow_of_le (f := id) fun _ => le_rfl).polynomiallyBounded_mul hQ
  refine negligible_of_le hbase fun n => ?_
  rw [one_div, ← div_eq_mul_inv]
  have hge : (2 : ℝ≥0) ^ n ≤ (@Fintype.card (P.Challenge n) (P.fintypeChallenge n) : ℝ≥0) := by
    exact_mod_cast P.challenge_card_ge n
  have hpos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := pow_pos (by norm_num) n
  exact div_le_div_of_nonneg_left zero_le hpos hge

/-! ### Unconditional Non-Degenerate Prime-Order Family Witness -/

/-- A concrete prime `q n ≥ 2 ^ n` for every security parameter `n`, selected via Euclid's theorem
(`Nat.exists_infinite_primes`). -/
noncomputable def concretePrimeOrder (n : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (2 ^ n))

/-- `concretePrimeOrder n` is prime and satisfies `2 ^ n ≤ concretePrimeOrder n`. -/
theorem concretePrimeOrder_spec (n : ℕ) :
    2 ^ n ≤ concretePrimeOrder n ∧ (concretePrimeOrder n).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (2 ^ n))

/-- Concrete unconditional inhabitant of `ECVRFFamilyParams` using the prime-order multiplicative
cyclic groups `Multiplicative (ZMod (concretePrimeOrder n))` with generator `ofAdd 1` and
challenge space `ZMod (concretePrimeOrder n)`. -/
noncomputable def concretePrimeECVRFFamilyParams : ECVRFFamilyParams where
  order := concretePrimeOrder
  prime_order n := (concretePrimeOrder_spec n).2
  Group n := Multiplicative (ZMod (concretePrimeOrder n))
  commGroup _ := inferInstance
  decidableEqGroup _ := inferInstance
  fintypeGroup n :=
    have : NeZero (concretePrimeOrder n) := ⟨(concretePrimeOrder_spec n).2.ne_zero⟩
    inferInstance
  card_eq n := by
    have : NeZero (concretePrimeOrder n) := ⟨(concretePrimeOrder_spec n).2.ne_zero⟩
    calc @Fintype.card (Multiplicative (ZMod (concretePrimeOrder n))) inferInstance
        = Fintype.card (ZMod (concretePrimeOrder n)) :=
          Fintype.card_congr Multiplicative.toAdd
      _ = concretePrimeOrder n := ZMod.card (concretePrimeOrder n)
  generator _ := Multiplicative.ofAdd 1
  generator_ne_one n := by
    have : Fact (concretePrimeOrder n).Prime := ⟨(concretePrimeOrder_spec n).2⟩
    intro h
    exact one_ne_zero (Multiplicative.ofAdd.injective h)
  Domain n := ZMod (concretePrimeOrder n)
  htc _ _ a := Multiplicative.ofAdd a
  Challenge n := ZMod (concretePrimeOrder n)
  fintypeChallenge n :=
    have : NeZero (concretePrimeOrder n) := ⟨(concretePrimeOrder_spec n).2.ne_zero⟩
    inferInstance
  nonemptyChallenge n :=
    have : NeZero (concretePrimeOrder n) := ⟨(concretePrimeOrder_spec n).2.ne_zero⟩
    inferInstance
  challengeEmb _ := Function.Embedding.refl _
  challenge_card_ge n := by
    have : NeZero (concretePrimeOrder n) := ⟨(concretePrimeOrder_spec n).2.ne_zero⟩
    rw [ZMod.card]
    exact (concretePrimeOrder_spec n).1

/-- **Unconditional Joint Non-Vacuity Witness for ECVRF**: `concretePrimeECVRFFamilyParams`
instantiates `ecvrfROVRFFamily` on non-degenerate prime-order cyclic groups of exponentially
growing order `q n ≥ 2 ^ n`, simultaneously satisfying `DomainRangeCorrect` and
`UniqueProvability`. -/
theorem ecvrf_concrete_prime_family_witness :
    let V := ecvrfROVRFFamily concretePrimeECVRFFamilyParams
    V.DomainRangeCorrect ∧ V.UniqueProvability ∧
      ∀ n, 2 ^ n ≤ concretePrimeECVRFFamilyParams.order n :=
  ⟨ecvrf_ro_vrfFamily_domainRangeCorrect concretePrimeECVRFFamilyParams,
   ecvrf_ro_vrfFamily_uniqueProvability concretePrimeECVRFFamilyParams,
   fun n => (concretePrimeOrder_spec n).1⟩

end AsymptoticECVRF

end Papers.arxiv_2506_14340
