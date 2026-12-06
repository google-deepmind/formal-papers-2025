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

public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrSignature
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
public import Papers.arxiv_2506_14340.Defs

import Mathlib.Tactic.Ring

/-!
# Ed25519 Signature Scheme, Schnorr Security Bridge, and Nonce-Bias Attacks (`arXiv:2506.14340`)

This module formalizes the mathematical properties of the Ed25519 signature equations in Section 3.1
of Njoku et al. (`arXiv:2506.14340`, `main.tex`, lines 155–179, Eqs. 1–3), connecting them directly
to upstream `CslibFrontier` Schnorr $\Sigma$-protocol, Fiat–Shamir EUF-CMA, and Edwards curve
modules.

## Main results

* `Papers.arxiv_2506_14340.ed25519_verify_complete`: completeness of Eqs. (1)–(3).
* `Papers.arxiv_2506_14340.ed25519Verify_iff_schnorr_accepts`: exact equivalence between
  Eq. (3) and `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`.
* `Papers.arxiv_2506_14340.ed25519_response_unique`: uniqueness of the accepting scalar `S`
  for fixed `(pk, m, R)` when `B ≠ 0` and `q` is prime.
* `Papers.arxiv_2506_14340.ed25519_special_soundness`: 2-forking discrete-logarithm extraction
  from two accepting signatures sharing commitment `R` with distinct challenges.
* `Papers.arxiv_2506_14340.ed25519_nonce_reuse_key_recovery` and
  `ed25519_known_nonce_key_recovery`: exact secret-key recovery under nonce reuse or leaked nonce
  (formalizing the entropy-sensitivity discussion at `main.tex:167, 179`).
* `Papers.arxiv_2506_14340.ed25519_schnorrROMScheme_correct` and
  `ed25519_eufCma_of_discreteLog`: direct bridge to `CslibFrontier` random-oracle Schnorr
  correctness and EUF-CMA security under the discrete-logarithm assumption (`main.tex:177`).
* `Papers.arxiv_2506_14340.edwardsCurveMod11_not_isSquare` and
  `edwardsCurveMod11_double_order4Point`: concrete non-degenerate Edwards-curve group-law witness
  via `EdwardsCurve`.
-/

public section

namespace Papers.arxiv_2506_14340

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Crypto.Protocols.ROMSignature Turing.MultiTapeTM
open scoped NNReal

section AlgebraicProperties

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- **Ed25519 Completeness** (Section 3.1, Eqs. 1–3, `main.tex:161-175`): every signature
`σ = (R, S)` computed by `ed25519Sign` under `pk = s · B` satisfies the verification equation
`S · B = R + H(R, pk, m) · pk`. -/
theorem ed25519_verify_complete (B : G) (H : G → G → M → ZMod q) (s r : ZMod q) (m : M) :
    ed25519Verify B H (ed25519PublicKey B s) m (ed25519Sign B H s r m) := by
  rw [ed25519Verify_iff, ed25519Sign_commitment, ed25519Sign_response, ed25519PublicKey_smul,
    add_smul, mul_smul]

/-- **Response Uniqueness**: over a group of prime exponent `q` with nonzero base point `B ≠ 0`,
fixing `(pk, m, R)` uniquely determines any accepting response scalar `S ∈ ZMod q`. -/
theorem ed25519_response_unique [Fact q.Prime] {B : G} (hB : B ≠ 0)
    (H : G → G → M → ZMod q) (pk : G) (m : M) {σ₁ σ₂ : Ed25519Signature G q}
    (hR : σ₁.commitment = σ₂.commitment)
    (h₁ : ed25519Verify B H pk m σ₁) (h₂ : ed25519Verify B H pk m σ₂) :
    σ₁.response = σ₂.response := by
  rw [ed25519Verify_iff] at h₁ h₂
  rw [hR] at h₁
  have hsub : (σ₁.response - σ₂.response) • B = 0 := by
    rw [sub_smul, h₁, h₂, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hB)

/-- **Known-Nonce Key Recovery** (`main.tex:167, 179`): if an attacker knows the nonce `r` used in
an Ed25519 signature `σ = ed25519Sign B H s r m` and the hash challenge `c = H(R, pk, m)` is
nonzero modulo prime `q`, then `(S - r) · c⁻¹` recovers the exact secret key `s`. -/
theorem ed25519_known_nonce_key_recovery [Fact q.Prime] (B : G) (H : G → G → M → ZMod q)
    (s r : ZMod q) (m : M)
    (hc : H (r • B) (ed25519PublicKey B s) m ≠ 0) :
    ((ed25519Sign B H s r m).response - r) * (H (r • B) (ed25519PublicKey B s) m)⁻¹ = s := by
  simp only [ed25519Sign_response, add_sub_cancel_left]
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- **Nonce-Reuse Key Recovery** (`main.tex:167, 179`): reusing the same nonce `r` across two
Ed25519 signatures `σ₁, σ₂` on messages `m₁, m₂` with distinct hash challenges `c₁ ≠ c₂`
modulo prime `q` uniquely reveals the secret key `s = (S₁ - S₂) · (c₁ - c₂)⁻¹`. -/
theorem ed25519_nonce_reuse_key_recovery [Fact q.Prime] (B : G) (H : G → G → M → ZMod q)
    (s r : ZMod q) (m₁ m₂ : M)
    (hne : H (r • B) (ed25519PublicKey B s) m₁ ≠ H (r • B) (ed25519PublicKey B s) m₂) :
    ((ed25519Sign B H s r m₁).response - (ed25519Sign B H s r m₂).response) *
      (H (r • B) (ed25519PublicKey B s) m₁ - H (r • B) (ed25519PublicKey B s) m₂)⁻¹ = s := by
  have hsub : H (r • B) (ed25519PublicKey B s) m₁ -
      H (r • B) (ed25519PublicKey B s) m₂ ≠ 0 := sub_ne_zero.mpr hne
  simp only [ed25519Sign_response]
  have hnum : (r + H (r • B) (ed25519PublicKey B s) m₁ * s) -
      (r + H (r • B) (ed25519PublicKey B s) m₂ * s) =
      (H (r • B) (ed25519PublicKey B s) m₁ - H (r • B) (ed25519PublicKey B s) m₂) * s := by ring
  rw [hnum, mul_comm, ← mul_assoc, inv_mul_cancel₀ hsub, one_mul]

end AlgebraicProperties

section SchnorrBridge

variable {q : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- **Exact Bridge to `CslibFrontier` Schnorr $\Sigma$-Protocol**: the Ed25519 verification
equation (Eq. 3, `main.tex:175`) coincides with acceptance in
`Cslib.Crypto.Protocols.SigmaProtocol.schnorr (Function.Embedding.refl (ZMod q)) B`. -/
theorem ed25519Verify_iff_schnorr_accepts [NeZero q] [DecidableEq G] (B : G)
    (H : G → G → M → ZMod q) (pk : G) (m : M) (σ : Ed25519Signature G q) :
    ed25519Verify B H pk m σ ↔
      (schnorr (Function.Embedding.refl (ZMod q)) B).Accepts
        pk σ.commitment (H σ.commitment pk m) σ.response := by
  rw [ed25519Verify_iff, schnorr_accepts_iff]
  rfl

/-- **2-Forking Special Soundness (Discrete-Log Witness Extraction)**: given two accepting Ed25519
signatures `(R, S₁)` and `(R, S₂)` sharing commitment `R` with distinct challenges `c₁ ≠ c₂`
modulo prime `q`, the Schnorr extractor `linearExtract` recovers a private key `s` with
`ed25519PublicKey B s = pk`. -/
theorem ed25519_special_soundness [Fact q.Prime] (B : G) (H : G → G → M → ZMod q) (pk : G)
    (m₁ m₂ : M) {σ₁ σ₂ : Ed25519Signature G q}
    (hR : σ₁.commitment = σ₂.commitment)
    (hc : H σ₁.commitment pk m₁ ≠ H σ₂.commitment pk m₂)
    (h₁ : ed25519Verify B H pk m₁ σ₁) (h₂ : ed25519Verify B H pk m₂ σ₂) :
    ed25519PublicKey B
      ((σ₁.response - σ₂.response) * (H σ₁.commitment pk m₁ - H σ₂.commitment pk m₂)⁻¹) = pk := by
  classical
  have ha₁ := (ed25519Verify_iff_schnorr_accepts B H pk m₁ σ₁).mp h₁
  have ha₂ := (ed25519Verify_iff_schnorr_accepts B H pk m₂ σ₂).mp h₂
  rw [← hR] at ha₂ hc
  have hex := schnorr_specialSoundness (ι := Function.Embedding.refl (ZMod q)) (g := B)
    pk σ₁.commitment (H σ₁.commitment pk m₁) σ₁.response (H σ₁.commitment pk m₂) σ₂.response
    hc ha₁ ha₂
  simpa [ed25519PublicKey_smul, linearExtract, smul_eq_mul, mul_comm, hR] using hex

/-- **Random-Oracle Completeness of Schnorr/Ed25519 Signatures**: recalls
`Cslib.Crypto.Protocols.SigmaProtocol.schnorrROMScheme_correct`. -/
theorem ed25519_schnorrROMScheme_correct [Fact q.Prime] [DecidableEq G] {C : Type} [Fintype C]
    [Nonempty C] [DecidableEq M] (ι : C ↪ ZMod q) (B : G) :
    (schnorrROMScheme (M := M) ι B).Correct :=
  schnorrROMScheme_correct ι B

/-- **EUF-CMA Security from Discrete-Log Hardness (`main.tex:177`)**: recalls
`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme`, formalizing the
Section 3.1 statement that integrity and authenticity of Schnorr/Ed25519 signatures follow from
the infeasibility of the discrete logarithm problem in a prime-order group family. -/
theorem ed25519_eufCma_of_discreteLog (F : PrimeOrderGroupFamily)
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n)) :=
  PrimeOrderGroupFamily.DiscreteLog.eufCma_schnorrNativeROMScheme
    hDL hdescription hwidth hwq hchallenge

end SchnorrBridge

/-! ### Concrete Edwards Curve and Ed25519 Non-Degenerate Witnesses -/

section ConcreteWitnesses

/-- Concrete Edwards curve `x² + y² = 1 + 2 x² y²` over `ZMod 11` (a prime field with non-square
parameter `d = 2`), grounding the Edwards-curve arithmetic referenced in Section 3.1 via
`EdwardsCurve`. -/
def edwardsCurveMod11 : EdwardsCurve (ZMod 11) where
  d := 2
  d_ne_zero := by decide
  d_ne_one := by decide

/-- `2` is a non-square in `ZMod 11`, so `EdwardsCurve.add` is total on `edwardsCurveMod11.Point`
with nonzero denominators (`EdwardsCurve.denom_ne_zero`). -/
theorem edwardsCurveMod11_not_isSquare : ¬ IsSquare edwardsCurveMod11.d := by
  rintro ⟨r, hr⟩
  have h : ∀ x : ZMod 11, x * x ≠ (2 : ZMod 11) := by decide
  exact h r hr.symm

/-- Non-degenerate Edwards-curve group-law witness: adding the order-4 point `(1, 0)` to itself on
`edwardsCurveMod11` produces the non-identity point `(0, -1)`. -/
theorem edwardsCurveMod11_double_order4Point :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let P := edwardsCurveMod11.order4Point
    let Q := edwardsCurveMod11.add edwardsCurveMod11_not_isSquare P P
    Q.x = 0 ∧ Q.y = -1 ∧ Q ≠ edwardsCurveMod11.zero := by
  have hne : (-1 : ZMod 11) ≠ 1 := by decide
  dsimp only
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hx : (edwardsCurveMod11.add edwardsCurveMod11_not_isSquare
      edwardsCurveMod11.order4Point edwardsCurveMod11.order4Point).x = 0 := by
    simp only [EdwardsCurve.add_x, EdwardsCurve.order4Point_x, EdwardsCurve.order4Point_y,
      mul_zero, add_zero, zero_div]
  have hy : (edwardsCurveMod11.add edwardsCurveMod11_not_isSquare
      edwardsCurveMod11.order4Point edwardsCurveMod11.order4Point).y = -1 := by
    simp only [EdwardsCurve.add_y, EdwardsCurve.order4Point_x, EdwardsCurve.order4Point_y,
      mul_zero, mul_one, zero_sub, sub_zero, div_one]
  refine ⟨hx, hy, ?_⟩
  intro h
  have hy0 := congrArg EdwardsCurve.Point.y h
  rw [hy, EdwardsCurve.zero_y] at hy0
  exact hne hy0

/-- Concrete non-degenerate Ed25519 joint-hypothesis witness in the prime-order group `ZMod 7`
with generator `B = 1`, private key `s = 3`, nonce `r = 5`, verifying completeness, uniqueness,
and nonce-reuse key recovery simultaneously. -/
theorem ed25519_nondegenerate_witness :
    let B : ZMod 7 := 1
    let H : ZMod 7 → ZMod 7 → Bool → ZMod 7 := fun _ _ b => if b then 2 else 5
    let s : ZMod 7 := 3
    let r : ZMod 7 := 5
    let pk := ed25519PublicKey B s
    let σ₁ := ed25519Sign B H s r true
    let σ₂ := ed25519Sign B H s r false
    B ≠ 0 ∧ ed25519Verify B H pk true σ₁ ∧ ed25519Verify B H pk false σ₂ ∧
      σ₁.commitment = σ₂.commitment ∧
      H σ₁.commitment pk true ≠ H σ₂.commitment pk false ∧
      (σ₁.response - σ₂.response) *
        (H σ₁.commitment pk true - H σ₂.commitment pk false)⁻¹ = s := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  dsimp only
  refine ⟨by decide, ed25519_verify_complete 1 _ 3 5 true,
    ed25519_verify_complete 1 _ 3 5 false, rfl, by decide, ?_⟩
  exact ed25519_nonce_reuse_key_recovery (q := 7) 1 _ 3 5 true false (by decide)

end ConcreteWitnesses

end Papers.arxiv_2506_14340
