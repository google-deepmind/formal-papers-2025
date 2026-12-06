module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Garimella, Austin Ebel, Brandon
   Reagen, "EinHops: Einsum Notation for Expressive Homomorphic Operations on RNS-CKKS Tensors",
   arXiv:2507.07972v1, https://arxiv.org/abs/2507.07972. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linter.Style

/-!
# RNS-CKKS Algebraic Foundations (Section 2.1 of `arXiv:2507.07972v1`)

This module formalizes the ring-theoretic foundations of the RNS-CKKS homomorphic encryption
scheme presented in Section 2.1 (`main.tex`, lines 212–246):

- The negacyclic polynomial quotient ring `R_Q = (ZMod Q)[X] / (X^N + 1)` (`CkksRing Q N`).
- Ciphertext pairs `ct = (b(X), a(X)) ∈ R_Q × R_Q`, RLWE encryption
  `b(X) = -a(X) * s(X) + m(X) + e(X)`, decryption `m'(X) = b(X) + a(X) * s(X) = m(X) + e(X)`,
  homomorphic addition, plaintext-ciphertext scaling, degree-2 ciphertext multiplication, and
  key-switched relinearization (`ckksRelinearize`, `ckksDecrypt_relinearize`).
- Ring-level Galois automorphisms `X ↦ X^g` for odd `g` (`negacyclicGalois`) and key-switched
  ciphertext rotation (`CkksCiphertext.galoisRotate`, `ckksDecrypt_galoisRotate`).
- Canonical slot decoding: complex decoding homomorphism (`slotDecodeHom`), real-coefficient
  canonical embedding ring isomorphism `ℝ[X]/(X^(2M) + 1) ≃+* (Fin M → ℂ)` (`realSlotEquiv`,
  `ckksRealCanonicalEquiv`), and `Δ`-scaled integer rounding/encoding (`ckksEncodeInt`,
  `ckksDecodeScaled_encodeInt_error`).
- Residue Number System (RNS) decomposition via the Chinese Remainder Theorem, lifting
  `ZMod Q_L ≃+* ∀ i, ZMod (q i)` to `R_{Q_L} ≃+* ∀ i, R_{q_i}`, approximate CKKS rescaling
  (`ckksRescaleInt`, `ckksRescaleIntMod`, `ckksDecodeScaled_rescaleInt_error`), and exact
  level-dropping modulus projection `R_{Q_{l+1}} →+* R_{Q_l}`.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_07972

open Polynomial

/-- The negacyclic ideal `(X^N + 1)` in `R[X]`. -/
@[expose]
public noncomputable def negacyclicIdeal (R : Type*) [CommRing R] (N : ℕ) : Ideal R[X] :=
  Ideal.span {(X : R[X]) ^ N + 1}

/-- The negacyclic polynomial quotient ring `R[X] / (X^N + 1)`. -/
public abbrev NegacyclicRing (R : Type*) [CommRing R] (N : ℕ) : Type _ :=
  R[X] ⧸ negacyclicIdeal R N

/-- The CKKS plaintext/ciphertext polynomial ring `R_Q = (ZMod Q)[X] / (X^N + 1)`
(Section 2.1, `main.tex:216`). -/
public abbrev CkksRing (Q N : ℕ) : Type :=
  NegacyclicRing (ZMod Q) N

/-- A CKKS ciphertext pair `(b(X), a(X))` in `R × R` (Section 2.1, `main.tex:216, 231`). -/
@[ext]
public structure CkksCiphertext (R : Type*) where
  /-- Masked body component `b(X) = -a(X) * s(X) + m(X) + e(X)`. -/
  b : R
  /-- Uniformly sampled mask component `a(X)`. -/
  a : R

/-- Componentwise homomorphic addition of CKKS ciphertexts (`main.tex:240`). -/
public def CkksCiphertext.add {R : Type*} [Add R] (ct₁ ct₂ : CkksCiphertext R) :
    CkksCiphertext R :=
  ⟨ct₁.b + ct₂.b, ct₁.a + ct₂.a⟩

/-- Plaintext-ciphertext multiplication `pt * ct` in `R × R`. -/
public def CkksCiphertext.ptMul {R : Type*} [Mul R] (pt : R) (ct : CkksCiphertext R) :
    CkksCiphertext R :=
  ⟨pt * ct.b, pt * ct.a⟩

/-- A degree-2 ciphertext triple `(c₀, c₁, c₂)` arising from homomorphic ciphertext-ciphertext
multiplication before relinearization (`main.tex:240`). -/
@[ext]
public structure CkksQuadCiphertext (R : Type*) where
  /-- Degree-0 term `b₁ * b₂`. -/
  c₀ : R
  /-- Degree-1 term `b₁ * a₂ + a₁ * b₂`. -/
  c₁ : R
  /-- Degree-2 term `a₁ * a₂`. -/
  c₂ : R

/-- Raw (un-relinearized) homomorphic ciphertext-ciphertext product (`main.tex:240`). -/
public def CkksCiphertext.mulRaw {R : Type*} [CommSemiring R] (ct₁ ct₂ : CkksCiphertext R) :
    CkksQuadCiphertext R :=
  ⟨ct₁.b * ct₂.b, ct₁.b * ct₂.a + ct₁.a * ct₂.b, ct₁.a * ct₂.a⟩

/-- RLWE encryption `ct = (-a * s + m + e, a)` in a commutative ring `R` (`main.tex:231`). -/
public def ckksEncrypt {R : Type*} [CommRing R] (s a m e : R) : CkksCiphertext R :=
  ⟨-a * s + m + e, a⟩

@[simp]
public theorem CkksCiphertext.add_b {R : Type*} [Add R] (ct₁ ct₂ : CkksCiphertext R) :
    (ct₁.add ct₂).b = ct₁.b + ct₂.b := by
  rfl

@[simp]
public theorem CkksCiphertext.add_a {R : Type*} [Add R] (ct₁ ct₂ : CkksCiphertext R) :
    (ct₁.add ct₂).a = ct₁.a + ct₂.a := by
  rfl

@[simp]
public theorem CkksCiphertext.ptMul_b {R : Type*} [Mul R] (pt : R) (ct : CkksCiphertext R) :
    (ct.ptMul pt).b = pt * ct.b := by
  rfl

@[simp]
public theorem CkksCiphertext.ptMul_a {R : Type*} [Mul R] (pt : R) (ct : CkksCiphertext R) :
    (ct.ptMul pt).a = pt * ct.a := by
  rfl

@[simp]
public theorem ckksEncrypt_b {R : Type*} [CommRing R] (s a m e : R) :
    (ckksEncrypt s a m e).b = -a * s + m + e := by
  rfl

@[simp]
public theorem ckksEncrypt_a {R : Type*} [CommRing R] (s a m e : R) :
    (ckksEncrypt s a m e).a = a := by
  rfl

/-- RLWE decryption `m' = b + a * s` (`main.tex:232`). -/
public def ckksDecrypt {R : Type*} [CommRing R] (s : R) (ct : CkksCiphertext R) : R :=
  ct.b + ct.a * s

/-- Decryption of a degree-2 ciphertext `c₀ + c₁ * s + c₂ * s^2`. -/
public def ckksQuadDecrypt {R : Type*} [CommRing R] (s : R) (qct : CkksQuadCiphertext R) : R :=
  qct.c₀ + qct.c₁ * s + qct.c₂ * s ^ 2

/-- Exact RLWE decryption identity (`main.tex:233-237`):
`b + a * s = (-a * s + m + e) + a * s = m + e` in any commutative ring `R`
(in particular `CkksRing Q N`). -/
public theorem ckksDecrypt_encrypt {R : Type*} [CommRing R] (s a m e : R) :
    ckksDecrypt s (ckksEncrypt s a m e) = m + e := by
  dsimp only [ckksDecrypt, ckksEncrypt]
  ring

/-- Homomorphic addition preserves decryption linearly (`main.tex:240`). -/
public theorem ckksDecrypt_add {R : Type*} [CommRing R] (s : R) (ct₁ ct₂ : CkksCiphertext R) :
    ckksDecrypt s (ct₁.add ct₂) = ckksDecrypt s ct₁ + ckksDecrypt s ct₂ := by
  dsimp only [ckksDecrypt, CkksCiphertext.add]
  ring

/-- Decrypting the homomorphic sum of two fresh ciphertexts yields `(m₁ + m₂) + (e₁ + e₂)`
(`main.tex:240`). -/
public theorem ckksDecrypt_add_encrypt {R : Type*} [CommRing R]
    (s a₁ a₂ m₁ m₂ e₁ e₂ : R) :
    ckksDecrypt s ((ckksEncrypt s a₁ m₁ e₁).add (ckksEncrypt s a₂ m₂ e₂)) =
      (m₁ + m₂) + (e₁ + e₂) := by
  rw [ckksDecrypt_add, ckksDecrypt_encrypt, ckksDecrypt_encrypt]
  ring

/-- Plaintext-ciphertext multiplication scales the decrypted plaintext and noise
(`main.tex:240`). -/
public theorem ckksDecrypt_ptMul {R : Type*} [CommRing R] (s pt : R) (ct : CkksCiphertext R) :
    ckksDecrypt s (ct.ptMul pt) = pt * ckksDecrypt s ct := by
  dsimp only [ckksDecrypt, CkksCiphertext.ptMul]
  ring

/-- Homomorphic raw ciphertext multiplication decrypts to the product of decrypted messages
(`main.tex:240`). -/
public theorem ckksQuadDecrypt_mulRaw {R : Type*} [CommRing R]
    (s : R) (ct₁ ct₂ : CkksCiphertext R) :
    ckksQuadDecrypt s (ct₁.mulRaw ct₂) = ckksDecrypt s ct₁ * ckksDecrypt s ct₂ := by
  dsimp only [ckksQuadDecrypt, CkksCiphertext.mulRaw, ckksDecrypt]
  ring

/-- Decrypting the raw product of two fresh ciphertexts yields `(m₁ + e₁) * (m₂ + e₂)`
(`main.tex:240`). -/
public theorem ckksQuadDecrypt_mulRaw_encrypt {R : Type*} [CommRing R]
    (s a₁ a₂ m₁ m₂ e₁ e₂ : R) :
    ckksQuadDecrypt s ((ckksEncrypt s a₁ m₁ e₁).mulRaw (ckksEncrypt s a₂ m₂ e₂)) =
      (m₁ + e₁) * (m₂ + e₂) := by
  rw [ckksQuadDecrypt_mulRaw, ckksDecrypt_encrypt, ckksDecrypt_encrypt]

/-- Relinearization of a degree-2 ciphertext `(c₀, c₁, c₂)` using a gadget-decomposed
relinearization key `evk : Fin L → CkksCiphertext R` (`main.tex:240`).
For `L = 1` with `decomp 0 = qct.c₂` and `B 0 = 1`, this is direct relinearization;
in general `∑ i, decomp i * B i = qct.c₂` reduces noise growth. -/
public def ckksRelinearize {R : Type*} [CommRing R] {L : ℕ}
    (qct : CkksQuadCiphertext R) (decomp : Fin L → R)
    (evk : Fin L → CkksCiphertext R) : CkksCiphertext R :=
  ⟨qct.c₀ + ∑ i : Fin L, decomp i * (evk i).b,
   qct.c₁ + ∑ i : Fin L, decomp i * (evk i).a⟩

/-- Decryption of a relinearized degree-2 ciphertext recovers `ckksQuadDecrypt s qct` plus
the key-switching noise `∑ i, decomp i * e_evk i` (`main.tex:240`). -/
public theorem ckksDecrypt_relinearize {R : Type*} [CommRing R] {L : ℕ}
    (s : R) (qct : CkksQuadCiphertext R) (decomp B e_evk : Fin L → R)
    (evk : Fin L → CkksCiphertext R)
    (hdecomp : ∑ i : Fin L, decomp i * B i = qct.c₂)
    (hevk : ∀ i : Fin L, ckksDecrypt s (evk i) = B i * s ^ 2 + e_evk i) :
    ckksDecrypt s (ckksRelinearize qct decomp evk) =
      ckksQuadDecrypt s qct + ∑ i : Fin L, decomp i * e_evk i := by
  have hsum : (∑ i : Fin L, decomp i * (evk i).b) + (∑ i : Fin L, decomp i * (evk i).a) * s =
      ∑ i : Fin L, decomp i * (B i * s ^ 2 + e_evk i) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hevk i
    unfold ckksDecrypt at hi
    calc decomp i * (evk i).b + decomp i * (evk i).a * s
        = decomp i * ((evk i).b + (evk i).a * s) := by ring
      _ = decomp i * (B i * s ^ 2 + e_evk i) := by rw [hi]
  calc ckksDecrypt s (ckksRelinearize qct decomp evk)
      = qct.c₀ + qct.c₁ * s +
          ((∑ i : Fin L, decomp i * (evk i).b) + (∑ i : Fin L, decomp i * (evk i).a) * s) := by
        unfold ckksDecrypt ckksRelinearize
        ring
    _ = qct.c₀ + qct.c₁ * s + ∑ i : Fin L, decomp i * (B i * s ^ 2 + e_evk i) := by rw [hsum]
    _ = qct.c₀ + qct.c₁ * s + (∑ i : Fin L, decomp i * B i) * s ^ 2 +
          ∑ i : Fin L, decomp i * e_evk i := by
        simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
        ring
    _ = ckksQuadDecrypt s qct + ∑ i : Fin L, decomp i * e_evk i := by
        rw [hdecomp]
        rfl

/-- End-to-end relinearized homomorphic multiplication of two fresh ciphertexts (`main.tex:240`). -/
public theorem ckksDecrypt_mulRelin_encrypt {R : Type*} [CommRing R] {L : ℕ}
    (s a₁ a₂ m₁ m₂ e₁ e₂ : R) (decomp B e_evk : Fin L → R)
    (evk : Fin L → CkksCiphertext R)
    (hdecomp : ∑ i : Fin L, decomp i * B i =
      ((ckksEncrypt s a₁ m₁ e₁).mulRaw (ckksEncrypt s a₂ m₂ e₂)).c₂)
    (hevk : ∀ i : Fin L, ckksDecrypt s (evk i) = B i * s ^ 2 + e_evk i) :
    ckksDecrypt s (ckksRelinearize ((ckksEncrypt s a₁ m₁ e₁).mulRaw (ckksEncrypt s a₂ m₂ e₂))
        decomp evk) =
      (m₁ + e₁) * (m₂ + e₂) + ∑ i : Fin L, decomp i * e_evk i := by
  rw [ckksDecrypt_relinearize s _ decomp B e_evk evk hdecomp hevk, ckksQuadDecrypt_mulRaw_encrypt]

/-! ### Canonical Slot Encoding and SIMD Homomorphism (`main.tex:227-228, 240`) -/

/-- Canonical slot decoding homomorphism from `K[X] / (X^N + 1)` to `Fin S → K`, evaluating a
plaintext polynomial at `S` roots `ζ j` of `X^N + 1` (`main.tex:227, 240`). -/
public noncomputable def slotDecodeHom {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) :
    NegacyclicRing K N →+* (Fin S → K) :=
  Ideal.Quotient.lift (negacyclicIdeal K N)
    (RingHom.pi fun j ↦ Polynomial.evalRingHom (ζ j))
    (by
      intro p hp
      rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      ext j
      change Polynomial.eval (ζ j) ((X ^ N + 1) * q) = 0
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hζ j, zero_mul])

/-- Evaluating `slotDecodeHom` on a quotient class `mk p` recovers `fun j ↦ p.eval (ζ j)`. -/
@[simp]
public theorem slotDecodeHom_mk {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (p : K[X]) (j : Fin S) :
    slotDecodeHom ζ hζ (Ideal.Quotient.mk (negacyclicIdeal K N) p) j = p.eval (ζ j) := by
  rfl

/-- Polynomial addition in `K[X] / (X^N + 1)` corresponds to element-wise SIMD addition on slots
(`main.tex:227, 240`). -/
public theorem slotDecodeHom_add {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (p q : NegacyclicRing K N) (j : Fin S) :
    slotDecodeHom ζ hζ (p + q) j = slotDecodeHom ζ hζ p j + slotDecodeHom ζ hζ q j := by
  simp only [map_add, Pi.add_apply]

/-- Polynomial multiplication in `K[X] / (X^N + 1)` corresponds to element-wise SIMD
multiplication on slots (`main.tex:227, 240`). -/
public theorem slotDecodeHom_mul {K : Type*} [CommRing K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (p q : NegacyclicRing K N) (j : Fin S) :
    slotDecodeHom ζ hζ (p * q) j = slotDecodeHom ζ hζ p j * slotDecodeHom ζ hζ q j := by
  simp only [map_mul, Pi.mul_apply]

/-- Over a field `K`, if the `S` evaluation roots `ζ : Fin S → K` of `X^N + 1` are pairwise
distinct, every cleartext vector `v : Fin S → K` is encoded by some polynomial class in
`K[X] / (X^N + 1)` (`main.tex:227`). -/
public theorem slotDecodeHom_surjective {K : Type*} [Field K] {N S : ℕ}
    (ζ : Fin S → K) (hζ : ∀ j, ζ j ^ N + 1 = 0) (hinj : Function.Injective ζ) :
    Function.Surjective (slotDecodeHom ζ hζ) := by
  intro v
  classical
  refine ⟨Ideal.Quotient.mk (negacyclicIdeal K N) (Lagrange.interpolate Finset.univ ζ v), ?_⟩
  ext j
  rw [slotDecodeHom_mk]
  exact Lagrange.eval_interpolate_at_node v (fun _ _ _ _ h ↦ hinj h) (Finset.mem_univ j)

/-- The `S` odd `2N`-th complex roots of unity `ζ_j = exp(π * i * (2j + 1) / N)` used for
CKKS canonical slot encoding (`main.tex:227`). -/
public noncomputable def ckksComplexRoots (N S : ℕ) (j : Fin S) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (2 * (j.val : ℂ) + 1) / (N : ℂ))

/-- Every `ckksComplexRoots N S j` (for `N ≠ 0`) is a root of `X^N + 1`. -/
public theorem ckksComplexRoots_pow_add_one {N S : ℕ} (hN : N ≠ 0) (j : Fin S) :
    ckksComplexRoots N S j ^ N + 1 = 0 := by
  unfold ckksComplexRoots
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have harg : (N : ℂ) * ((Real.pi : ℂ) * Complex.I * (2 * (j.val : ℂ) + 1) / (N : ℂ)) =
      (2 * (j.val : ℂ)) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    field_simp [hN']
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
  have h2 : Complex.exp ((2 * (j.val : ℂ)) * ((Real.pi : ℂ) * Complex.I)) = 1 := by
    have hmul : (2 * (j.val : ℂ)) * ((Real.pi : ℂ) * Complex.I) =
        (j.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hmul, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [h2]
  ring

/-- For `S ≤ N`, the `S` complex roots `ckksComplexRoots N S` (in particular the `N / 2` slots
of CKKS) are pairwise distinct. -/
public theorem ckksComplexRoots_injective {N S : ℕ} (hS : S ≤ N) :
    Function.Injective (ckksComplexRoots N S) := by
  intro j₁ j₂ h
  by_cases hN : N = 0
  · subst hN
    exact Fin.elim0 (Fin.cast (Nat.eq_zero_of_le_zero hS) j₁)
  · unfold ckksComplexRoots at h
    rw [Complex.exp_eq_exp_iff_exists_int] at h
    rcases h with ⟨k, hk⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have him : Real.pi * (2 * (j₁.val : ℝ) + 1) / (N : ℝ) =
        Real.pi * (2 * (j₂.val : ℝ) + 1) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      have hIm := congr_arg Complex.im hk
      have hleft : Complex.im ((Real.pi : ℂ) * Complex.I * (2 * (j₁.val : ℂ) + 1) / (N : ℂ)) =
          Real.pi * (2 * (j₁.val : ℝ) + 1) / (N : ℝ) := by
        have h1 : (Real.pi : ℂ) * Complex.I * (2 * (j₁.val : ℂ) + 1) / (N : ℂ) =
            ((Real.pi * (2 * (j₁.val : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.mul_I_im, Complex.ofReal_re]
      have hright : Complex.im ((Real.pi : ℂ) * Complex.I * (2 * (j₂.val : ℂ) + 1) / (N : ℂ) +
            (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          Real.pi * (2 * (j₂.val : ℝ) + 1) / (N : ℝ) + (k : ℝ) * (2 * Real.pi) := by
        have h2 : (Real.pi : ℂ) * Complex.I * (2 * (j₂.val : ℂ) + 1) / (N : ℂ) =
            ((Real.pi * (2 * (j₂.val : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have h3 : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [Complex.add_im, h2, h3, Complex.mul_I_im, Complex.mul_I_im,
          Complex.ofReal_re, Complex.ofReal_re]
      linarith
    have hdiff : ((j₁.val : ℝ) - (j₂.val : ℝ)) = (k : ℝ) * (N : ℝ) := by
      have hmul := congr_arg (· * (N : ℝ)) him
      field_simp [ne_of_gt hNpos, hpi] at hmul
      linarith
    have hj₁ : (j₁.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le j₁.isLt hS)
    have hj₂ : (j₂.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (lt_of_lt_of_le j₂.isLt hS)
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Nat.cast_nonneg (α := ℝ) j₁.val]
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith [Nat.cast_nonneg (α := ℝ) j₂.val]
    subst hk0
    have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by
      simp only [Int.cast_zero, zero_mul] at hdiff
      linarith
    exact Fin.ext (Nat.cast_injective hval)

/-- Any `N / 2`-slot complex cleartext vector can be interpolated into `ℂ[X] / (X^N + 1)` so that
canonical slot decoding turns polynomial addition and multiplication into exact SIMD slot
operations (`main.tex:227`). -/
public theorem ckksComplexDecode_surjective {N : ℕ} (hN : N ≠ 0) :
    Function.Surjective
      (slotDecodeHom (ckksComplexRoots N (N / 2)) (ckksComplexRoots_pow_add_one hN)) :=
  slotDecodeHom_surjective (ckksComplexRoots N (N / 2)) (ckksComplexRoots_pow_add_one hN)
    (ckksComplexRoots_injective (Nat.div_le_self N 2))

/-! ### Real-Coefficient Canonical Embedding Isomorphism & Δ-Scaling (`main.tex:227-228`) -/

/-- Canonical ring map `ℝ[X]/(X^N + 1) →+* ℂ[X]/(X^N + 1)`. -/
public noncomputable def realToComplexQuot (N : ℕ) :
    NegacyclicRing ℝ N →+* NegacyclicRing ℂ N :=
  Ideal.Quotient.lift (negacyclicIdeal ℝ N)
    ((Ideal.Quotient.mk (negacyclicIdeal ℂ N)).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ)))
    (by
      intro p hp
      rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one]
      have hmem : (X : ℂ[X]) ^ N + 1 ∈ negacyclicIdeal ℂ N :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul])

/-- Real-coefficient canonical slot decoding homomorphism `ℝ[X]/(X^(2M) + 1) →+* (Fin M → ℂ)`
evaluating a real plaintext polynomial at `M` conjugate-distinct roots `ζ j` of `X^(2M) + 1`
(`main.tex:227`). -/
public noncomputable def realSlotDecodeHom {M : ℕ} (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0) :
    NegacyclicRing ℝ (2 * M) →+* (Fin M → ℂ) :=
  (slotDecodeHom ζ hroot).comp (realToComplexQuot (2 * M))

@[simp]
public theorem realSlotDecodeHom_mk {M : ℕ} (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0) (p : ℝ[X]) (j : Fin M) :
    realSlotDecodeHom ζ hroot (Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M)) p) j =
      (p.map (algebraMap ℝ ℂ)).eval (ζ j) := by
  rfl

private noncomputable def conjPoly (p : ℂ[X]) : ℂ[X] :=
  p.map (starRingEnd ℂ)

private noncomputable def rePoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (p.coeff k).re

private theorem conjPoly_eval (p : ℂ[X]) (z : ℂ) :
    (conjPoly p).eval z = star (p.eval (star z)) := by
  unfold conjPoly
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [starRingEnd_apply, star_mul, star_pow, star_star, mul_comm]

private theorem map_rePoly_of_conj (p : ℂ[X]) (hp : conjPoly p = p) :
    (rePoly p).map (algebraMap ℝ ℂ) = p := by
  ext k
  rw [Polynomial.coeff_map]
  have hsum : (rePoly p).coeff k =
      ∑ j ∈ Finset.range (p.natDegree + 1), if j = k then (p.coeff j).re else 0 := by
    unfold rePoly
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    exact Finsupp.single_apply
  rw [hsum]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      have hc := congr_arg (fun q : ℂ[X] ↦ q.coeff k) hp
      rw [conjPoly, Polynomial.coeff_map] at hc
      have him : (p.coeff k).im = 0 := Complex.conj_eq_iff_im.mp hc
      exact Complex.ext rfl (by change ((p.coeff k).re : ℂ).im = (p.coeff k).im; simp [him])
    · intro j _ hjk
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq hjk
    · intro hkn
      exact absurd (Finset.mem_range.mpr hk) hkn
  · rw [Finset.sum_eq_zero]
    · have h0 : p.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hk))
      rw [h0, map_zero]
    · intro j hj
      have hlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk)
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq (ne_of_lt hlt)

private theorem poly_eq_zero_of_roots_card_lt {p : ℂ[X]} {ι : Type*} [Fintype ι]
    (nodes : ι → ℂ) (hinj : Function.Injective nodes) (hdeg : p.natDegree < Fintype.card ι)
    (hroots : ∀ x : ι, p.eval (nodes x) = 0) : p = 0 := by
  by_contra hp0
  have hsub : Finset.univ.image nodes ⊆ p.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (hroots x))
  have hcard1 : Fintype.card ι ≤ p.roots.toFinset.card := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hinj]
    exact Finset.card_le_card hsub
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  omega

/-- Over `ℝ`, evaluation at `M` roots `ζ j` whose `2 * M` points `{ζ j, star (ζ j)}` are
distinct roots of `X^(2M) + 1` is a ring isomorphism `ℝ[X] / (X^(2M) + 1) ≃+* (Fin M → ℂ)`
(`main.tex:227`). -/
public theorem realSlotDecodeHom_bijective {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j)))) :
    Function.Bijective (realSlotDecodeHom ζ hroot) := by
  let nodes : Fin M ⊕ Fin M → ℂ := Sum.elim ζ (fun j ↦ star (ζ j))
  have hnodes_root : ∀ x, nodes x ^ (2 * M) + 1 = 0 := by
    rintro (j | j)
    · exact hroot j
    · change (star (ζ j)) ^ (2 * M) + 1 = 0
      rw [← star_pow, ← star_one, ← star_add, hroot j, star_zero]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    let d : ℝ[X] := (X : ℝ[X]) ^ (2 * M) + 1
    have hd : d.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
    let r : ℝ[X] := q %ₘ d
    have hrdeg : r.natDegree < 2 * M := by
      have hdeg := Polynomial.degree_modByMonic_lt q hd
      have hdd : d.degree = (2 * M : ℕ) := Polynomial.degree_X_pow_add_C (by omega) 1
      rw [hdd] at hdeg
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree hr0] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
    let rC : ℂ[X] := r.map (algebraMap ℝ ℂ)
    have hrCdeg : rC.natDegree < Fintype.card (Fin M ⊕ Fin M) := by
      have hcard : Fintype.card (Fin M ⊕ Fin M) = 2 * M := by
        rw [Fintype.card_sum, Fintype.card_fin]; omega
      rw [hcard]
      exact lt_of_le_of_lt Polynomial.natDegree_map_le hrdeg
    have hrCroots : ∀ y : Fin M ⊕ Fin M, rC.eval (nodes y) = 0 := by
      intro y
      have hdiv : q = r + d * (q /ₘ d) := (Polynomial.modByMonic_add_div q d).symm
      have hmap := congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hdiv
      have hqeval : (q.map (algebraMap ℝ ℂ)).eval (nodes y) = 0 := by
        rcases y with j | j
        · exact congr_fun hx j
        · change (q.map (algebraMap ℝ ℂ)).eval (star (ζ j)) = 0
          have hconj : conjPoly (q.map (algebraMap ℝ ℂ)) = q.map (algebraMap ℝ ℂ) := by
            unfold conjPoly
            rw [Polynomial.map_map]
            congr 1
            ext t
            change (starRingEnd ℂ) (t : ℂ) = (t : ℂ)
            exact Complex.conj_ofReal t
          have hev := conjPoly_eval (q.map (algebraMap ℝ ℂ)) (ζ j)
          rw [hconj] at hev
          have h0 : (q.map (algebraMap ℝ ℂ)).eval (ζ j) = 0 := congr_fun hx j
          rw [h0] at hev
          exact star_eq_zero.mp hev.symm
      have hdmap : d.map (algebraMap ℝ ℂ) = (X : ℂ[X]) ^ (2 * M) + 1 := by
        simp only [d, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      have hev := congr_arg (Polynomial.eval (nodes y)) hmap
      rw [Polynomial.map_add, Polynomial.map_mul, hdmap, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        hnodes_root y, zero_mul, add_zero] at hev
      exact hev.symm.trans hqeval
    have hrC0 : rC = 0 := poly_eq_zero_of_roots_card_lt nodes hdist hrCdeg hrCroots
    have hr0 : r = 0 := Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa only [rC, Polynomial.map_zero] using hrC0)
    have hqmem : q ∈ negacyclicIdeal ℝ (2 * M) := by
      rw [negacyclicIdeal, Ideal.mem_span_singleton]
      refine ⟨q /ₘ d, ?_⟩
      have hdiv : q = r + d * (q /ₘ d) := (Polynomial.modByMonic_add_div q d).symm
      rw [hr0, zero_add] at hdiv
      exact hdiv
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hqmem
  · intro v
    classical
    let w : Fin M ⊕ Fin M → ℂ := Sum.elim v (fun j ↦ star (v j))
    let p : ℂ[X] := Lagrange.interpolate Finset.univ nodes w
    have hcard : Fintype.card (Fin M ⊕ Fin M) = 2 * M := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    have hpdeg : p.natDegree < Fintype.card (Fin M ⊕ Fin M) := by
      have hd := Lagrange.degree_interpolate_lt w
        (fun x _ y _ h ↦ hdist h) (s := Finset.univ)
      rw [Finset.card_univ] at hd
      by_cases hp0 : p = 0
      · rw [hp0, Polynomial.natDegree_zero, hcard]; omega
      · rw [Polynomial.degree_eq_natDegree hp0] at hd
        exact WithBot.coe_lt_coe.mp hd
    have hconj_deg : (conjPoly p - p).natDegree < Fintype.card (Fin M ⊕ Fin M) :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
        (max_lt (lt_of_le_of_lt Polynomial.natDegree_map_le hpdeg) hpdeg)
    have hconj_eq : conjPoly p = p := by
      rw [← sub_eq_zero]
      refine poly_eq_zero_of_roots_card_lt nodes hdist hconj_deg fun y ↦ ?_
      rw [Polynomial.eval_sub, sub_eq_zero, conjPoly_eval]
      rcases y with j | j
      · have h1 : p.eval (star (ζ j)) = star (v j) := by
          change p.eval (nodes (Sum.inr j)) = w (Sum.inr j)
          exact Lagrange.eval_interpolate_at_node w (fun _ _ _ _ h ↦ hdist h) (Finset.mem_univ _)
        have h2 : p.eval (ζ j) = v j := by
          change p.eval (nodes (Sum.inl j)) = w (Sum.inl j)
          exact Lagrange.eval_interpolate_at_node w (fun _ _ _ _ h ↦ hdist h) (Finset.mem_univ _)
        change star (p.eval (star (ζ j))) = p.eval (ζ j)
        rw [h1, star_star, h2]
      · have h1 : p.eval (ζ j) = v j := by
          change p.eval (nodes (Sum.inl j)) = w (Sum.inl j)
          exact Lagrange.eval_interpolate_at_node w (fun _ _ _ _ h ↦ hdist h) (Finset.mem_univ _)
        have h2 : p.eval (star (ζ j)) = star (v j) := by
          change p.eval (nodes (Sum.inr j)) = w (Sum.inr j)
          exact Lagrange.eval_interpolate_at_node w (fun _ _ _ _ h ↦ hdist h) (Finset.mem_univ _)
        change star (p.eval (star (star (ζ j)))) = p.eval (star (ζ j))
        rw [star_star, h1, h2]
    refine ⟨Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M)) (rePoly p), ?_⟩
    ext j
    rw [realSlotDecodeHom_mk, map_rePoly_of_conj p hconj_eq]
    change p.eval (nodes (Sum.inl j)) = w (Sum.inl j)
    exact Lagrange.eval_interpolate_at_node w (fun _ _ _ _ h ↦ hdist h) (Finset.mem_univ _)

/-- Canonical real-coefficient ring isomorphism `ℝ[X]/(X^(2M) + 1) ≃+* (Fin M → ℂ)`
(`main.tex:227`). -/
public noncomputable def realSlotEquiv {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j)))) :
    NegacyclicRing ℝ (2 * M) ≃+* (Fin M → ℂ) :=
  RingEquiv.ofBijective (realSlotDecodeHom ζ hroot)
    (realSlotDecodeHom_bijective hM ζ hroot hdist)

/-- Applying `realSlotEquiv` agrees with `realSlotDecodeHom`. -/
public theorem realSlotEquiv_apply {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j))))
    (p : NegacyclicRing ℝ (2 * M)) :
    realSlotEquiv hM ζ hroot hdist p = realSlotDecodeHom ζ hroot p := by
  rfl

/-- The `2 * M` roots `{ckksComplexRoots (2*M) M j, star (ckksComplexRoots (2*M) M j)}` are
pairwise distinct. -/
public theorem ckksComplexRoots_distinct (M : ℕ) :
    Function.Injective
      (Sum.elim (ckksComplexRoots (2 * M) M) (fun j ↦ star (ckksComplexRoots (2 * M) M j))) := by
  let idx : Fin M ⊕ Fin M → Fin (2 * M) :=
    Sum.elim (fun j ↦ ⟨j.val, by omega⟩) (fun j ↦ ⟨2 * M - 1 - j.val, by omega⟩)
  have hidx_inj : Function.Injective idx := by
    rintro (a | a) (b | b) h <;> simp only [idx, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congr_arg Sum.inl (Fin.ext h)
    · exfalso; omega
    · exfalso; omega
    · exact congr_arg Sum.inr (Fin.ext (by omega))
  have hlink : ∀ x : Fin M ⊕ Fin M,
      Sum.elim (ckksComplexRoots (2 * M) M)
        (fun j ↦ star (ckksComplexRoots (2 * M) M j)) x =
      ckksComplexRoots (2 * M) (2 * M) (idx x) := by
    rintro (j | j)
    · rfl
    · simp only [Sum.elim_inr, idx, ckksComplexRoots]
      rw [Complex.star_def, ← Complex.exp_conj]
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-1, ?_⟩
      have hM0 : (M : ℂ) ≠ 0 := by
        intro h
        have : M = 0 := Nat.cast_eq_zero.mp h
        subst this
        exact Fin.elim0 j
      have hcast : ((2 * M - 1 - j.val : ℕ) : ℂ) = 2 * (M : ℂ) - 1 - (j.val : ℂ) := by
        have hle : 1 + j.val ≤ 2 * M := by omega
        have h1 : 2 * M - 1 - j.val = 2 * M - (1 + j.val) := by omega
        rw [h1, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        ring
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_add,
        Complex.conj_natCast, map_ofNat, map_one, hcast, Int.cast_neg, Int.cast_one,
        Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hM0]
      ring
  intro x y hxy
  rw [hlink x, hlink y] at hxy
  exact hidx_inj (ckksComplexRoots_injective (le_refl (2 * M)) hxy)

/-- CKKS real-coefficient canonical embedding ring isomorphism
`ℝ[X]/(X^(2M) + 1) ≃+* (Fin M → ℂ)` at `ckksComplexRoots (2*M) M` (`main.tex:227`). -/
public noncomputable def ckksRealCanonicalEquiv {M : ℕ} (hM : 0 < M) :
    NegacyclicRing ℝ (2 * M) ≃+* (Fin M → ℂ) :=
  realSlotEquiv hM (ckksComplexRoots (2 * M) M)
    (ckksComplexRoots_pow_add_one (by omega)) (ckksComplexRoots_distinct M)

/-- Canonical degree-`< 2 * M` real polynomial representative of a slot vector `v : Fin M → ℂ`. -/
public noncomputable def realCanonicalPoly {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j))))
    (v : Fin M → ℂ) : ℝ[X] :=
  Quotient.out ((realSlotEquiv hM ζ hroot hdist).symm v) %ₘ ((X : ℝ[X]) ^ (2 * M) + 1)

/-- `realCanonicalPoly` has degree strictly less than `2 * M` and decodes to `v`. -/
public theorem realCanonicalPoly_spec {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j))))
    (v : Fin M → ℂ) :
    (realCanonicalPoly hM ζ hroot hdist v).natDegree < 2 * M ∧
      realSlotDecodeHom ζ hroot
        (Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M))
          (realCanonicalPoly hM ζ hroot hdist v)) = v := by
  let d : ℝ[X] := (X : ℝ[X]) ^ (2 * M) + 1
  have hd : d.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  let q := Quotient.out ((realSlotEquiv hM ζ hroot hdist).symm v)
  have hdeg : (q %ₘ d).natDegree < 2 * M := by
    have h1 := Polynomial.degree_modByMonic_lt q hd
    have h2 : d.degree = (2 * M : ℕ) := Polynomial.degree_X_pow_add_C (by omega) 1
    rw [h2] at h1
    by_cases h0 : q %ₘ d = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0] at h1
      exact WithBot.coe_lt_coe.mp h1
  have hmk : Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M)) (q %ₘ d) =
      (realSlotEquiv hM ζ hroot hdist).symm v := by
    have hdiv : q = q %ₘ d + d * (q /ₘ d) := (Polynomial.modByMonic_add_div q d).symm
    have hsub : q - q %ₘ d = d * (q /ₘ d) := sub_eq_of_eq_add' hdiv
    have hmem : q - q %ₘ d ∈ negacyclicIdeal ℝ (2 * M) := by
      rw [hsub, negacyclicIdeal, Ideal.mem_span_singleton]
      exact ⟨q /ₘ d, rfl⟩
    have heq : Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M)) (q %ₘ d) =
        Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M)) q :=
      (Ideal.Quotient.eq.mpr hmem).symm
    rw [heq]
    exact Quotient.out_eq _
  refine ⟨hdeg, ?_⟩
  change realSlotEquiv hM ζ hroot hdist
    (Ideal.Quotient.mk (negacyclicIdeal ℝ (2 * M)) (q %ₘ d)) = v
  rw [hmk, RingEquiv.apply_symm_apply]

/-- Coefficientwise rounding of a real polynomial `ℝ[X]` to an integer polynomial `ℤ[X]`
(`main.tex:228`). -/
public noncomputable def roundPoly (p : ℝ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (round (p.coeff k))

private theorem roundPoly_coeff (p : ℝ[X]) (k : ℕ) :
    (roundPoly p).coeff k = if k ≤ p.natDegree then round (p.coeff k) else 0 := by
  unfold roundPoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hsum : (∑ j ∈ Finset.range (p.natDegree + 1),
      (Polynomial.lcoeff ℤ k) (Polynomial.monomial j (round (p.coeff j)))) =
      ∑ j ∈ Finset.range (p.natDegree + 1), if j = k then round (p.coeff j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    exact Finsupp.single_apply
  rw [hsum]
  by_cases hk : k ≤ p.natDegree
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro j _ hjk
      rw [ite_eq_right_iff]
      intro heq
      exact absurd heq hjk
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    have hlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_le.mp hk)
    rw [ite_eq_right_iff]
    intro heq
    exact absurd heq (ne_of_lt hlt)

/-- CKKS integer-polynomial encoding with scaling factor `Δ` (`main.tex:228`):
scales `v` by `Δ`, inverts the real canonical embedding, and rounds coefficients to `ℤ[X]`. -/
public noncomputable def ckksEncodeInt {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j))))
    (Δ : ℝ) (v : Fin M → ℂ) : ℤ[X] :=
  roundPoly (realCanonicalPoly hM ζ hroot hdist (fun j ↦ (Δ : ℂ) * v j))

/-- Reduce a CKKS integer-encoded polynomial into `CkksRing Q (2 * M) = (ZMod Q)[X]/(X^(2M)+1)`. -/
public noncomputable def ckksEncodePlaintext {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j))))
    (Q : ℕ) (Δ : ℝ) (v : Fin M → ℂ) : CkksRing Q (2 * M) :=
  Ideal.Quotient.mk (negacyclicIdeal (ZMod Q) (2 * M))
    ((ckksEncodeInt hM ζ hroot hdist Δ v).map (Int.castRingHom (ZMod Q)))

/-- CKKS scaled decoding of an integer polynomial `m : ℤ[X]` at roots `ζ` with factor `Δ`
(`main.tex:228`). -/
public noncomputable def ckksDecodeScaled {M : ℕ} (ζ : Fin M → ℂ) (Δ : ℝ)
    (m : ℤ[X]) : Fin M → ℂ :=
  fun j ↦ (Δ : ℂ)⁻¹ * (m.map (algebraMap ℤ ℂ)).eval (ζ j)

private theorem norm_root_eq_one {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N + 1 = 0) :
    ‖z‖ = 1 := by
  have h1 : z ^ N = -1 := eq_neg_of_add_eq_zero_left hz
  have hnorm : ‖z‖ ^ N = 1 := by
    rw [← norm_pow, h1, norm_neg, norm_one]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  exact (pow_eq_one_iff_of_nonneg hnn (Nat.ne_of_gt hN)).mp hnorm

/-- CKKS Δ-scaling & integer rounding error bound (`main.tex:228`):
decoding `ckksEncodeInt Δ v` at scale `Δ > 0` recovers `v` up to at most `M / Δ` per slot. -/
public theorem ckksDecodeScaled_encodeInt_error {M : ℕ} (hM : 0 < M) (ζ : Fin M → ℂ)
    (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0)
    (hdist : Function.Injective (Sum.elim ζ (fun j ↦ star (ζ j))))
    {Δ : ℝ} (hΔ : 0 < Δ) (v : Fin M → ℂ) (j : Fin M) :
    ‖ckksDecodeScaled ζ Δ (ckksEncodeInt hM ζ hroot hdist Δ v) j - v j‖ ≤
      (M : ℝ) / Δ := by
  let p := realCanonicalPoly hM ζ hroot hdist (fun j ↦ (Δ : ℂ) * v j)
  obtain ⟨hpdeg, hpdec⟩ := realCanonicalPoly_spec hM ζ hroot hdist (fun j ↦ (Δ : ℂ) * v j)
  let m := roundPoly p
  have hpeval : (p.map (algebraMap ℝ ℂ)).eval (ζ j) = (Δ : ℂ) * v j := by
    simpa only [realSlotDecodeHom_mk] using congr_fun hpdec j
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hΔ)
  have hdiff : ckksDecodeScaled ζ Δ (ckksEncodeInt hM ζ hroot hdist Δ v) j - v j =
      (Δ : ℂ)⁻¹ * (((m.map (algebraMap ℤ ℝ) - p).map (algebraMap ℝ ℂ)).eval (ζ j)) := by
    change ckksDecodeScaled ζ Δ m j - v j = _
    unfold ckksDecodeScaled
    rw [Polynomial.map_sub, Polynomial.eval_sub, Polynomial.map_map, hpeval]
    have hmap : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
      RingHom.ext fun x ↦ by simp only [eq_intCast]
    rw [hmap]
    field_simp [hΔc]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hΔ)]
  let r : ℝ[X] := m.map (algebraMap ℤ ℝ) - p
  have hr_deg : r.natDegree < 2 * M := by
    have hm_deg : (m.map (algebraMap ℤ ℝ)).natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [Polynomial.coeff_map, roundPoly_coeff]
      have hnot : ¬ n ≤ p.natDegree := not_le.mpr hn
      simp only [hnot, ↓reduceIte, map_zero]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
      (max_lt (lt_of_le_of_lt hm_deg hpdeg) hpdeg)
  have heval_sum : (r.map (algebraMap ℝ ℂ)).eval (ζ j) =
      ∑ k ∈ Finset.range (2 * M), ((r.coeff k : ℝ) : ℂ) * ζ j ^ k := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) hr_deg (ζ j)]
    refine Finset.sum_congr rfl fun k _ ↦ rfl
  have hnorm_sum : ‖(r.map (algebraMap ℝ ℂ)).eval (ζ j)‖ ≤ (M : ℝ) := by
    rw [heval_sum]
    have hle := norm_sum_le (Finset.range (2 * M)) (fun k ↦ ((r.coeff k : ℝ) : ℂ) * ζ j ^ k)
    refine le_trans hle ?_
    have hterm : ∀ k ∈ Finset.range (2 * M),
        ‖((r.coeff k : ℝ) : ℂ) * ζ j ^ k‖ ≤ (1 / 2 : ℝ) := by
      intro k _
      rw [norm_mul, norm_pow, norm_root_eq_one (by omega) (hroot j), one_pow, mul_one,
        Complex.norm_real]
      by_cases hk : k ≤ p.natDegree
      · have hrc : r.coeff k = (round (p.coeff k) : ℝ) - p.coeff k := by
          simp only [r, Polynomial.coeff_sub, Polynomial.coeff_map, eq_intCast, m, roundPoly_coeff,
            hk, ↓reduceIte]
        rw [hrc, Real.norm_eq_abs, abs_sub_comm]
        exact abs_sub_round (p.coeff k)
      · have hrc : r.coeff k = 0 := by
          simp only [r, Polynomial.coeff_sub, Polynomial.coeff_map, eq_intCast, m, roundPoly_coeff,
            hk, ↓reduceIte, Int.cast_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk),
            sub_zero]
        rw [hrc, norm_zero]
        norm_num
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith
  calc Δ⁻¹ * ‖(r.map (algebraMap ℝ ℂ)).eval (ζ j)‖
      ≤ Δ⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr (le_of_lt hΔ))
    _ = (M : ℝ) / Δ := by ring

/-! ### Ring-Level Galois Automorphisms (`main.tex:240`) -/

/-- Ring-level Galois endomorphism `X ↦ X ^ g` on `NegacyclicRing R N = R[X] / (X^N + 1)`
for any odd integer `g` (`main.tex:240`). -/
public noncomputable def negacyclicGalois (R : Type*) [CommRing R] (N g : ℕ)
    (hg : g % 2 = 1) : NegacyclicRing R N →+* NegacyclicRing R N :=
  Ideal.Quotient.lift (negacyclicIdeal R N)
    ((Ideal.Quotient.mk (negacyclicIdeal R N)).comp (Polynomial.compRingHom ((X : R[X]) ^ g)))
    (by
      intro p hp
      rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, map_mul, Polynomial.coe_compRingHom]
      have hX : (Ideal.Quotient.mk (negacyclicIdeal R N)) ((X : R[X]) ^ N) = -1 := by
        have hmem : (X : R[X]) ^ N + 1 ∈ negacyclicIdeal R N :=
          Ideal.subset_span (Set.mem_singleton _)
        have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
        rw [map_add, map_one] at h0
        exact eq_neg_of_add_eq_zero_left h0
      have hcomp : ((X : R[X]) ^ N + 1).comp ((X : R[X]) ^ g) = ((X : R[X]) ^ g) ^ N + 1 := by
        simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
      have hpow : (Ideal.Quotient.mk (negacyclicIdeal R N)) (((X : R[X]) ^ g) ^ N + 1) = 0 := by
        rw [← pow_mul, mul_comm g N, pow_mul, map_add, map_pow, map_one, hX,
          Odd.neg_one_pow (Nat.odd_iff.mpr hg), neg_add_cancel]
      rw [hcomp, hpow, zero_mul])

@[simp]
public theorem negacyclicGalois_mk (R : Type*) [CommRing R] (N g : ℕ) (hg : g % 2 = 1)
    (p : R[X]) :
    negacyclicGalois R N g hg (Ideal.Quotient.mk (negacyclicIdeal R N) p) =
      Ideal.Quotient.mk (negacyclicIdeal R N) (p.comp ((X : R[X]) ^ g)) := by
  unfold negacyclicGalois
  rw [Ideal.Quotient.lift_mk]
  rfl

/-- Applying `negacyclicGalois` for `g = 1` is the identity on `NegacyclicRing R N`. -/
public theorem negacyclicGalois_one (R : Type*) [CommRing R] (N : ℕ) :
    negacyclicGalois R N 1 (by decide) = RingHom.id _ := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [negacyclicGalois_mk, pow_one, Polynomial.comp_X, RingHom.id_apply]

/-- Composing two Galois automorphisms multiplies their exponents: `g₁` then `g₂` equals
`g₂ * g₁`. -/
public theorem negacyclicGalois_comp (R : Type*) [CommRing R] (N g₁ g₂ : ℕ)
    (hg₁ : g₁ % 2 = 1) (hg₂ : g₂ % 2 = 1) :
    (negacyclicGalois R N g₁ hg₁).comp (negacyclicGalois R N g₂ hg₂) =
      negacyclicGalois R N (g₂ * g₁) (by rw [Nat.mul_mod, hg₁, hg₂]) := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingHom.coe_comp, Function.comp_apply, negacyclicGalois_mk, Polynomial.comp_assoc,
    Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm g₁ g₂]

/-- Key-switched homomorphic Galois rotation of an RLWE ciphertext `(b, a)` using a rotation key
`rk` encrypting `B i * negacyclicGalois g s` under `s` (`main.tex:240`). -/
public noncomputable def CkksCiphertext.galoisRotate {R : Type*} [CommRing R] {N L : ℕ}
    (g : ℕ) (hg : g % 2 = 1) (ct : CkksCiphertext (NegacyclicRing R N))
    (decomp : Fin L → NegacyclicRing R N)
    (rk : Fin L → CkksCiphertext (NegacyclicRing R N)) :
    CkksCiphertext (NegacyclicRing R N) :=
  ⟨negacyclicGalois R N g hg ct.b + ∑ i : Fin L, decomp i * (rk i).b,
   ∑ i : Fin L, decomp i * (rk i).a⟩

/-- Decrypting `ct.galoisRotate` recovers `negacyclicGalois R N g hg (ckksDecrypt s ct)` plus
the key-switching noise (`main.tex:240`). -/
public theorem ckksDecrypt_galoisRotate {R : Type*} [CommRing R] {N L : ℕ}
    (g : ℕ) (hg : g % 2 = 1) (s : NegacyclicRing R N)
    (ct : CkksCiphertext (NegacyclicRing R N))
    (decomp B e_rk : Fin L → NegacyclicRing R N)
    (rk : Fin L → CkksCiphertext (NegacyclicRing R N))
    (hdecomp : ∑ i : Fin L, decomp i * B i = negacyclicGalois R N g hg ct.a)
    (hrk : ∀ i : Fin L, ckksDecrypt s (rk i) = B i * negacyclicGalois R N g hg s + e_rk i) :
    ckksDecrypt s (ct.galoisRotate g hg decomp rk) =
      negacyclicGalois R N g hg (ckksDecrypt s ct) + ∑ i : Fin L, decomp i * e_rk i := by
  unfold ckksDecrypt CkksCiphertext.galoisRotate
  simp only [Finset.sum_mul, add_assoc, map_add, map_mul]
  have hsum : (∑ i : Fin L, decomp i * (rk i).b) + ∑ i : Fin L, decomp i * (rk i).a * s =
      ∑ i : Fin L, decomp i * (B i * negacyclicGalois R N g hg s + e_rk i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := hrk i
    unfold ckksDecrypt at hi
    calc decomp i * (rk i).b + decomp i * (rk i).a * s
        = decomp i * ((rk i).b + (rk i).a * s) := by ring
      _ = decomp i * (B i * negacyclicGalois R N g hg s + e_rk i) := by rw [hi]
  rw [show negacyclicGalois R N g hg ct.b +
        (∑ i : Fin L, decomp i * (rk i).b + ∑ i : Fin L, decomp i * (rk i).a * s) =
      negacyclicGalois R N g hg ct.b +
        ((∑ i : Fin L, decomp i * (rk i).b) + ∑ i : Fin L, decomp i * (rk i).a * s) from
    by ring]
  rw [hsum]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hdecomp]

/-! ### Approximate CKKS Rescaling (`main.tex:245`) -/

/-- Approximate CKKS polynomial rescaling dividing coefficients of `p : ℤ[X]` by an RNS modulus
`q : ℕ` and rounding to nearest integers (`main.tex:245`). -/
public noncomputable def ckksRescaleInt (q : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (round ((p.coeff k : ℝ) / (q : ℝ)))

private theorem ckksRescaleInt_coeff (q : ℕ) (p : ℤ[X]) (k : ℕ) :
    (ckksRescaleInt q p).coeff k =
      if k ≤ p.natDegree then round ((p.coeff k : ℝ) / (q : ℝ)) else 0 := by
  unfold ckksRescaleInt
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hsum : (∑ j ∈ Finset.range (p.natDegree + 1),
      (Polynomial.lcoeff ℤ k) (Polynomial.monomial j (round ((p.coeff j : ℝ) / (q : ℝ))))) =
      ∑ j ∈ Finset.range (p.natDegree + 1),
        if j = k then round ((p.coeff j : ℝ) / (q : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    exact Finsupp.single_apply
  rw [hsum]
  by_cases hk : k ≤ p.natDegree
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
    · intro j _ hjk; rw [ite_eq_right_iff]; intro heq; exact absurd heq hjk
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hmem
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro j hj
    have hlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_le.mp hk)
    rw [ite_eq_right_iff]; intro heq; exact absurd heq (ne_of_lt hlt)

/-- Polynomial-level approximate CKKS rescaling bound (`main.tex:245`):
at any root `z` of `X^(2M) + 1`, rescaling `p` of degree `< 2 * M` by `q > 0` matches
`(q : ℂ)⁻¹ * p.eval z` within `M`. -/
public theorem ckksRescaleInt_eval_error {M q : ℕ} (hM : 0 < M) (_hq : 0 < q) (p : ℤ[X])
    (hp : p.natDegree < 2 * M) {z : ℂ} (hz : z ^ (2 * M) + 1 = 0) :
    ‖((ckksRescaleInt q p).map (algebraMap ℤ ℂ)).eval z -
        (q : ℂ)⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval z)‖ ≤ (M : ℝ) := by
  let r : ℝ[X] := (ckksRescaleInt q p).map (algebraMap ℤ ℝ) -
    Polynomial.C ((q : ℝ)⁻¹) * p.map (algebraMap ℤ ℝ)
  have hr_deg : r.natDegree < 2 * M := by
    have h1 : ((ckksRescaleInt q p).map (algebraMap ℤ ℝ)).natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [Polynomial.coeff_map, ckksRescaleInt_coeff]
      have hnot : ¬ n ≤ p.natDegree := not_le.mpr hn
      simp only [hnot, ↓reduceIte, map_zero]
    have h2 : (Polynomial.C ((q : ℝ)⁻¹) * p.map (algebraMap ℤ ℝ)).natDegree ≤ p.natDegree :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) Polynomial.natDegree_map_le
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt h1 hp)
      (lt_of_le_of_lt h2 hp))
  have hdiff : ((ckksRescaleInt q p).map (algebraMap ℤ ℂ)).eval z -
      (q : ℂ)⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval z) =
      (r.map (algebraMap ℝ ℂ)).eval z := by
    dsimp only [r]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.map_map, Polynomial.map_map]
    have hmap : (algebraMap ℝ ℂ).comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ :=
      RingHom.ext fun x ↦ by simp only [eq_intCast]
    rw [hmap]
    congr 2
    symm
    rw [map_inv₀, map_natCast]
  rw [hdiff, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (algebraMap ℝ ℂ) hr_deg z]
  change ‖∑ k ∈ Finset.range (2 * M), (algebraMap ℝ ℂ) (r.coeff k) * z ^ k‖ ≤ (M : ℝ)
  have hle := norm_sum_le (Finset.range (2 * M))
    (fun k ↦ ((r.coeff k : ℝ) : ℂ) * z ^ k)
  refine le_trans hle ?_
  have hterm : ∀ k ∈ Finset.range (2 * M), ‖((r.coeff k : ℝ) : ℂ) * z ^ k‖ ≤ (1 / 2 : ℝ) := by
    intro k _
    rw [norm_mul, norm_pow, norm_root_eq_one (by omega) hz, one_pow, mul_one, Complex.norm_real]
    by_cases hk : k ≤ p.natDegree
    · have hrc : r.coeff k =
          (round ((p.coeff k : ℝ) / (q : ℝ)) : ℝ) - (p.coeff k : ℝ) / (q : ℝ) := by
        simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          eq_intCast, ckksRescaleInt_coeff, hk, ↓reduceIte]
        ring
      rw [hrc, Real.norm_eq_abs, abs_sub_comm]
      exact abs_sub_round _
    · have hrc : r.coeff k = 0 := by
        simp only [r, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          eq_intCast, ckksRescaleInt_coeff, hk, ↓reduceIte, Int.cast_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk), mul_zero, sub_zero]
      rw [hrc, norm_zero]
      norm_num
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  linarith

/-- Scaled decoding of a CKKS-rescaled polynomial at scale `Δ` matches exact division by `Δ * q`
within `M / Δ` per slot (`main.tex:245`). -/
public theorem ckksDecodeScaled_rescaleInt_error {M q : ℕ} (hM : 0 < M) (hq : 0 < q)
    (ζ : Fin M → ℂ) (hroot : ∀ j, ζ j ^ (2 * M) + 1 = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (p : ℤ[X]) (hp : p.natDegree < 2 * M) (j : Fin M) :
    ‖ckksDecodeScaled ζ Δ (ckksRescaleInt q p) j -
        ((Δ : ℂ) * (q : ℂ))⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval (ζ j))‖ ≤ (M : ℝ) / Δ := by
  unfold ckksDecodeScaled
  have hfac : (Δ : ℂ)⁻¹ * ((ckksRescaleInt q p).map (algebraMap ℤ ℂ)).eval (ζ j) -
      ((Δ : ℂ) * (q : ℂ))⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval (ζ j)) =
      (Δ : ℂ)⁻¹ * (((ckksRescaleInt q p).map (algebraMap ℤ ℂ)).eval (ζ j) -
        (q : ℂ)⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval (ζ j))) := by
    rw [mul_inv]
    ring
  rw [hfac, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hΔ)]
  calc Δ⁻¹ * ‖((ckksRescaleInt q p).map (algebraMap ℤ ℂ)).eval (ζ j) -
          (q : ℂ)⁻¹ * ((p.map (algebraMap ℤ ℂ)).eval (ζ j))‖
      ≤ Δ⁻¹ * (M : ℝ) := mul_le_mul_of_nonneg_left
          (ckksRescaleInt_eval_error hM hq p hp (hroot j)) (inv_nonneg.mpr (le_of_lt hΔ))
    _ = (M : ℝ) / Δ := by ring

/-- Centered integer lift of a modular polynomial in `(ZMod Q)[X]` (`main.tex:245`). -/
public noncomputable def centeredLiftPoly {Q : ℕ} (p : (ZMod Q)[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.monomial k (ZMod.valMinAbs (p.coeff k))

/-- Approximate CKKS modular rescaling `(ZMod (Q * q))[X] → (ZMod Q)[X]`: lifts centered
residues modulo `Q * q`, divides by `q` with rounding, and reduces modulo `Q` (`main.tex:245`). -/
public noncomputable def ckksRescaleIntMod (Q q : ℕ) (p : (ZMod (Q * q))[X]) : (ZMod Q)[X] :=
  (ckksRescaleInt q (centeredLiftPoly p)).map (Int.castRingHom (ZMod Q))

/-- When an integer polynomial `m` has coefficients strictly inside `(-Q*q/2, Q*q/2)`,
`ckksRescaleIntMod Q q` on its reduction modulo `Q * q` equals `(ckksRescaleInt q m) mod Q`. -/
public theorem ckksRescaleIntMod_of_small {Q q : ℕ} (hQq : 0 < Q * q) (m : ℤ[X])
    (hsmall : ∀ k, 2 * |(m.coeff k)| < (Q * q : ℤ)) :
    ckksRescaleIntMod Q q (m.map (Int.castRingHom (ZMod (Q * q)))) =
      (ckksRescaleInt q m).map (Int.castRingHom (ZMod Q)) := by
  have hne : NeZero (Q * q) := ⟨Nat.ne_of_gt hQq⟩
  have hlift : centeredLiftPoly (m.map (Int.castRingHom (ZMod (Q * q)))) = m := by
    ext k
    unfold centeredLiftPoly
    rw [← Polynomial.lcoeff_apply, map_sum]
    have hsum : (∑ j ∈ Finset.range ((m.map (Int.castRingHom (ZMod (Q * q)))).natDegree + 1),
        (Polynomial.lcoeff ℤ k) (Polynomial.monomial j
          (ZMod.valMinAbs ((m.map (Int.castRingHom (ZMod (Q * q)))).coeff j)))) =
        ∑ j ∈ Finset.range ((m.map (Int.castRingHom (ZMod (Q * q)))).natDegree + 1),
          if j = k then
            ZMod.valMinAbs (m.coeff j : ZMod (Q * q))
          else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Polynomial.coeff_map, eq_intCast]
      exact Finsupp.single_apply
    rw [hsum]
    by_cases hk : k < (m.map (Int.castRingHom (ZMod (Q * q)))).natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        have hk' := hsmall k
        have h1 : -((Q * q : ℕ) : ℤ) < m.coeff k * 2 := by
          push_cast; linarith [neg_abs_le (m.coeff k)]
        have h2 : m.coeff k * 2 ≤ ((Q * q : ℕ) : ℤ) := by
          push_cast; linarith [le_abs_self (m.coeff k)]
        exact (ZMod.valMinAbs_spec (m.coeff k : ZMod (Q * q)) (m.coeff k)).mpr ⟨rfl, ⟨h1, h2⟩⟩
      · intro j _ hjk; rw [ite_eq_right_iff]; intro heq; exact absurd heq hjk
      · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
    · rw [Finset.sum_eq_zero]
      · have hm0 : (m.coeff k : ZMod (Q * q)) = 0 := by
          have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hk))
          simpa [Polynomial.coeff_map, eq_intCast] using hc
        have hdvd : ((Q * q : ℕ) : ℤ) ∣ m.coeff k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm0
        rcases hdvd with ⟨t, ht⟩
        have hsmallk := hsmall k
        rw [ht] at hsmallk
        have ht0 : t = 0 := by
          have habs : |((Q * q : ℕ) : ℤ) * t| = ((Q * q : ℕ) : ℤ) * |t| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
          rw [habs] at hsmallk
          push_cast at hsmallk
          have hQqZ : (0 : ℤ) < (Q : ℤ) * (q : ℤ) := by exact_mod_cast hQq
          by_contra hne0
          have h1 : 1 ≤ |t| := by
            rcases Int.lt_trichotomy t 0 with hlt | rfl | hgt
            · rw [abs_of_neg hlt]; omega
            · exact absurd rfl hne0
            · rw [abs_of_pos hgt]; omega
          nlinarith
        rw [ht, ht0, mul_zero]
      · intro j hj
        have hlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk)
        rw [ite_eq_right_iff]; intro heq; exact absurd heq (ne_of_lt hlt)
  unfold ckksRescaleIntMod
  rw [hlift]

/-! ### Residual Number System (RNS) CRT Decomposition & Level Dropping (`main.tex:242-245`) -/

private theorem zmod_ringHom_eq {n : ℕ} {R : Type*} [Ring R] (f g : ZMod n →+* R) : f = g := by
  ext x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, map_intCast]

/-- Ring equivalence between `ZMod (∏ i : Fin n, q i)` and `∀ i : Fin n, ZMod (q i)` for pairwise
coprime RNS moduli `q : Fin n → ℕ` (`main.tex:242`). -/
public noncomputable def rnsZModEquiv :
    ∀ {n : ℕ} (q : Fin n → ℕ), Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)) →
      ZMod (∏ i : Fin n, q i) ≃+* ((i : Fin n) → ZMod (q i))
  | 0, q, _ =>
      { toFun := fun _ i ↦ Fin.elim0 i
        invFun := fun _ ↦ 0
        left_inv := fun x ↦ by
          have h1 : (∏ i : Fin 0, q i) = 1 := Finset.prod_empty
          have hsub : Subsingleton (ZMod (∏ i : Fin 0, q i)) := h1 ▸ inferInstance
          exact @Subsingleton.elim _ hsub _ _
        right_inv := fun f ↦ by ext i; exact Fin.elim0 i
        map_mul' := fun _ _ ↦ by ext i; exact Fin.elim0 i
        map_add' := fun _ _ ↦ by ext i; exact Fin.elim0 i }
  | n + 1, q, hcop =>
      let hcop_head : Nat.Coprime (q 0) (∏ i : Fin n, q i.succ) :=
        Nat.Coprime.prod_right fun i _ ↦ hcop (Fin.succ_ne_zero i).symm
      let hcop_tail : Pairwise (fun i j : Fin n ↦ Nat.Coprime (q i.succ) (q j.succ)) :=
        fun _ _ hij ↦ hcop (Fin.succ_injective _ |>.ne hij)
      let eProd : ZMod (∏ i : Fin (n + 1), q i) ≃+*
          ZMod (q 0) × ZMod (∏ i : Fin n, q i.succ) :=
        (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).trans (ZMod.chineseRemainder hcop_head)
      let eTail : ZMod (∏ i : Fin n, q i.succ) ≃+* ((i : Fin n) → ZMod (q i.succ)) :=
        rnsZModEquiv (fun i ↦ q i.succ) hcop_tail
      let ePi : ZMod (q 0) × ((i : Fin n) → ZMod (q i.succ)) ≃+*
          ((i : Fin (n + 1)) → ZMod (q i)) :=
        { toFun := fun p i ↦ Fin.cases p.1 p.2 i
          invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun f ↦ by
            ext i
            exact Fin.cases rfl (fun _ ↦ rfl) i
          map_mul' := fun _ _ ↦ by
            ext i
            exact Fin.cases rfl (fun _ ↦ rfl) i
          map_add' := fun _ _ ↦ by
            ext i
            exact Fin.cases rfl (fun _ ↦ rfl) i }
      (eProd.trans (RingEquiv.prodCongr (RingEquiv.refl _) eTail)).trans ePi

/-- Every coordinate `i` of `rnsZModEquiv` is the canonical residue reduction
`ZMod.castHom (dvd_prod) (ZMod (q i))`. -/
public theorem rnsZModEquiv_apply :
    ∀ {n : ℕ} (q : Fin n → ℕ) (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
      (z : ZMod (∏ i : Fin n, q i)) (i : Fin n),
      rnsZModEquiv q hcop z i =
        ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i)) z
  | 0, _, _, _, i => Fin.elim0 i
  | n + 1, q, hcop, z, i => by
      have hcop_head : Nat.Coprime (q 0) (∏ k : Fin n, q k.succ) :=
        Nat.Coprime.prod_right fun k _ ↦ hcop (Fin.succ_ne_zero k).symm
      have hcop_tail : Pairwise (fun a b : Fin n ↦ Nat.Coprime (q a.succ) (q b.succ)) :=
        fun _ _ hab ↦ hcop (Fin.succ_injective _ |>.ne hab)
      refine Fin.cases ?_ ?_ i
      · change (ZMod.chineseRemainder hcop_head
            (ZMod.ringEquivCongr (Fin.prod_univ_succ q) z)).1 = _
        have hcomp : ((RingHom.fst (ZMod (q 0)) (ZMod (∏ j : Fin n, q j.succ))).comp
            (ZMod.chineseRemainder hcop_head).toRingHom).comp
            (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).toRingHom =
            ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ 0)) (ZMod (q 0)) :=
          zmod_ringHom_eq _ _
        exact congr_fun (congr_arg DFunLike.coe hcomp) z
      · intro j
        change rnsZModEquiv (fun k : Fin n ↦ q k.succ) hcop_tail
            (ZMod.chineseRemainder hcop_head
              (ZMod.ringEquivCongr (Fin.prod_univ_succ q) z)).2 j = _
        rw [rnsZModEquiv_apply]
        have hcomp : ((ZMod.castHom (Finset.dvd_prod_of_mem (fun k : Fin n ↦ q k.succ)
            (Finset.mem_univ j)) (ZMod (q j.succ))).comp
            ((RingHom.snd (ZMod (q 0)) (ZMod (∏ k : Fin n, q k.succ))).comp
              (ZMod.chineseRemainder hcop_head).toRingHom)).comp
            (ZMod.ringEquivCongr (Fin.prod_univ_succ q)).toRingHom =
            ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ j.succ)) (ZMod (q j.succ)) :=
          zmod_ringHom_eq _ _
        exact congr_fun (congr_arg DFunLike.coe hcomp) z

private noncomputable def polyRingEquivPi {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] (e : A ≃+* ((i : ι) → B i)) :
    A[X] ≃+* ((i : ι) → (B i)[X]) := by
  classical
  let toFun : A[X] →+* ((i : ι) → (B i)[X]) :=
    RingHom.pi fun i ↦ Polynomial.mapRingHom ((Pi.evalRingHom B i).comp e.toRingHom)
  let invFun : ((i : ι) → (B i)[X]) → A[X] := fun p ↦
    let D := Finset.univ.sup (fun i ↦ (p i).natDegree) + 1
    ∑ k ∈ Finset.range D, Polynomial.monomial k (e.symm fun i ↦ (p i).coeff k)
  refine RingEquiv.ofBijective toFun ⟨?_, ?_⟩
  · intro p₁ p₂ h
    ext k
    apply e.injective
    ext i
    have hi := congr_arg (fun f ↦ (f i).coeff k) h
    have hcoeff : ∀ p : A[X], (toFun p i).coeff k = e (p.coeff k) i := fun p ↦ by
      change (p.map ((Pi.evalRingHom B i).comp e.toRingHom)).coeff k = _
      rw [Polynomial.coeff_map]
      rfl
    rw [hcoeff, hcoeff] at hi
    exact hi
  · intro p
    refine ⟨invFun p, ?_⟩
    ext i k
    have hcoeff : ∀ q : A[X], (toFun q i).coeff k = e (q.coeff k) i := fun q ↦ by
      change (q.map ((Pi.evalRingHom B i).comp e.toRingHom)).coeff k = _
      rw [Polynomial.coeff_map]
      rfl
    rw [hcoeff]
    have hsum : (invFun p).coeff k =
        ∑ j ∈ Finset.range (Finset.univ.sup (fun t ↦ (p t).natDegree) + 1),
          if j = k then e.symm (fun t ↦ (p t).coeff j) else 0 := by
      dsimp only [invFun]
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      exact Finsupp.single_apply
    rw [hsum]
    by_cases hk : k < Finset.univ.sup (fun t ↦ (p t).natDegree) + 1
    · rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, RingEquiv.apply_symm_apply]
      · intro j _ hjk
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq hjk
      · intro hkn
        exact absurd (Finset.mem_range.mpr hk) hkn
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Pi.zero_apply, Polynomial.coeff_eq_zero_of_natDegree_lt]
        have hle : (p i).natDegree ≤ Finset.univ.sup (fun t ↦ (p t).natDegree) :=
          Finset.le_sup (f := fun t ↦ (p t).natDegree) (Finset.mem_univ i)
        have hkge : Finset.univ.sup (fun t ↦ (p t).natDegree) + 1 ≤ k := not_lt.mp hk
        exact lt_of_le_of_lt hle (Nat.lt_of_succ_le hkge)
      · intro j hj
        have hlt : j < k := lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hk)
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq (ne_of_lt hlt)

private theorem polyRingEquivPi_apply {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] (e : A ≃+* ((i : ι) → B i)) (p : A[X]) (i : ι) :
    polyRingEquivPi e p i = p.map ((Pi.evalRingHom B i).comp e.toRingHom) :=
  rfl

/-- Lifting any finite product ring isomorphism `A ≃+* ∀ i, B i` to the negacyclic polynomial
quotient rings `A[X] / (X^N + 1) ≃+* ∀ i, (B i)[X] / (X^N + 1)`. -/
public noncomputable def negacyclicRingEquivPi {A : Type*} [CommRing A] {ι : Type*} [Fintype ι]
    {B : ι → Type*} [∀ i, CommRing (B i)] (e : A ≃+* ((i : ι) → B i)) (N : ℕ) :
    NegacyclicRing A N ≃+* ((i : ι) → NegacyclicRing (B i) N) := by
  let ψ := polyRingEquivPi e
  have hψ_mod : ψ ((X : A[X]) ^ N + 1) = fun i ↦ (X : (B i)[X]) ^ N + 1 := by
    ext i
    simp only [ψ, polyRingEquivPi_apply, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
  let fwd : NegacyclicRing A N →+* ((i : ι) → NegacyclicRing (B i) N) :=
    Ideal.Quotient.lift (negacyclicIdeal A N)
      ((RingHom.pi fun i ↦ (Ideal.Quotient.mk (negacyclicIdeal (B i) N)).comp
        (Pi.evalRingHom (fun j ↦ (B j)[X]) i)).comp ψ.toRingHom)
      (by
        intro p hp
        rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        ext i
        change Ideal.Quotient.mk (negacyclicIdeal (B i) N) (ψ (((X : A[X]) ^ N + 1) * q) i) = 0
        rw [map_mul, Pi.mul_apply, hψ_mod, map_mul]
        have hmem : (X : (B i)[X]) ^ N + 1 ∈ negacyclicIdeal (B i) N :=
          Ideal.subset_span (Set.mem_singleton _)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul])
  refine RingEquiv.ofBijective fwd ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, negacyclicIdeal, Ideal.mem_span_singleton]
    have hmem : ∀ i, ψ p i ∈ negacyclicIdeal (B i) N := fun i ↦ by
      have hi := congr_fun hx i
      exact Ideal.Quotient.eq_zero_iff_mem.mp hi
    choose q hq using fun i ↦ Ideal.mem_span_singleton.mp (hmem i)
    refine ⟨ψ.symm q, ψ.injective ?_⟩
    rw [map_mul, hψ_mod, RingEquiv.apply_symm_apply]
    funext i
    exact hq i
  · intro y
    choose p hp using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    refine ⟨Ideal.Quotient.mk (negacyclicIdeal A N) (ψ.symm p), ?_⟩
    ext i
    change Ideal.Quotient.mk (negacyclicIdeal (B i) N) (ψ (ψ.symm p) i) = y i
    rw [RingEquiv.apply_symm_apply, hp i]

/-- RNS polynomial ring isomorphism (`main.tex:242`): for pairwise coprime moduli
`q₀, …, q_L` with `Q_L = ∏ i, q_i`, the CKKS polynomial ring `R_{Q_L} = Z_{Q_L}[X] / (X^N + 1)`
is ring-isomorphic to the product of limb rings `∏ i, R_{q_i}`, so all polynomial additions and
multiplications execute independently in parallel per RNS limb. -/
public noncomputable def rnsPolyRingEquiv {L N : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j))) :
    CkksRing (∏ i : Fin (L + 1), q i) N ≃+* ((i : Fin (L + 1)) → CkksRing (q i) N) :=
  negacyclicRingEquivPi (rnsZModEquiv q hcop) N

/-- Evaluating limb `i` of `rnsPolyRingEquiv` on a polynomial class `mk p` reduces the
coefficients of `p` modulo `q i`. -/
public theorem rnsPolyRingEquiv_mk {L N : ℕ} (q : Fin (L + 1) → ℕ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (p : (ZMod (∏ i : Fin (L + 1), q i))[X]) (i : Fin (L + 1)) :
    rnsPolyRingEquiv q hcop (Ideal.Quotient.mk (negacyclicIdeal _ N) p) i =
      Ideal.Quotient.mk (negacyclicIdeal (ZMod (q i)) N)
        (p.map (ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ i)) (ZMod (q i)))) := by
  change Ideal.Quotient.mk _ (p.map ((Pi.evalRingHom _ i).comp (rnsZModEquiv q hcop).toRingHom)) = _
  congr 2
  ext z
  exact rnsZModEquiv_apply q hcop z i

/-- Level-dropping RNS modulus reduction `R_{Q_{l+1}} →+* R_{Q_l}` dropping the top modulus
`q_{l+1}` (`main.tex:245`). -/
public noncomputable def rnsDropLevel {l N : ℕ} (q : Fin (l + 2) → ℕ) :
    CkksRing (∏ i : Fin (l + 2), q i) N →+*
      CkksRing (∏ i : Fin (l + 1), q i.castSucc) N :=
  have hdvd : (∏ i : Fin (l + 1), q i.castSucc) ∣ (∏ i : Fin (l + 2), q i) := by
    rw [Fin.prod_univ_castSucc q]
    exact dvd_mul_right _ _
  Ideal.Quotient.lift (negacyclicIdeal _ N)
    ((Ideal.Quotient.mk (negacyclicIdeal _ N)).comp
      (Polynomial.mapRingHom (ZMod.castHom hdvd _)))
    (by
      intro p hp
      rw [negacyclicIdeal, Ideal.mem_span_singleton] at hp
      rcases hp with ⟨r, rfl⟩
      simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_one, map_mul]
      have hmem : (X : (ZMod (∏ i : Fin (l + 1), q i.castSucc))[X]) ^ N + 1 ∈
          negacyclicIdeal _ N :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul])

/-- Dropping the top RNS prime `q_{l+1}` corresponds in the RNS limb representation to forgetting
the last limb while keeping limbs `0, …, l` intact (`main.tex:245`). -/
public theorem rnsDropLevel_commutes_rnsPolyRingEquiv {l N : ℕ} (q : Fin (l + 2) → ℕ)
    (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j)))
    (x : CkksRing (∏ i : Fin (l + 2), q i) N) (i : Fin (l + 1)) :
    rnsPolyRingEquiv (fun j : Fin (l + 1) ↦ q j.castSucc)
        (fun _ _ hab ↦ hcop (Fin.castSucc_injective _ |>.ne hab)) (rnsDropLevel q x) i =
      rnsPolyRingEquiv q hcop x i.castSucc := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hdvd : (∏ j : Fin (l + 1), q j.castSucc) ∣ (∏ j : Fin (l + 2), q j) := by
    rw [Fin.prod_univ_castSucc q]
    exact dvd_mul_right _ _
  have hL := rnsPolyRingEquiv_mk (N := N) (fun j : Fin (l + 1) ↦ q j.castSucc)
    (fun _ _ hab ↦ hcop (Fin.castSucc_injective _ |>.ne hab))
    (p.map (ZMod.castHom hdvd (ZMod (∏ j : Fin (l + 1), q j.castSucc)))) i
  have hR := rnsPolyRingEquiv_mk (N := N) q hcop p i.castSucc
  change rnsPolyRingEquiv (fun j : Fin (l + 1) ↦ q j.castSucc)
      (fun a b hab ↦ hcop (Fin.castSucc_injective _ |>.ne hab))
      (Ideal.Quotient.mk (negacyclicIdeal _ N)
        (p.map (ZMod.castHom hdvd (ZMod (∏ j : Fin (l + 1), q j.castSucc))))) i = _
  rw [hL, hR, Polynomial.map_map]
  congr 2
  exact zmod_ringHom_eq _ _

/-- Non-vacuity witness for RNS-CKKS: three pairwise coprime moduli `(3, 5, 7)` (so `Q = 105`),
ring degree `N = 4`, RNS ring isomorphism onto the 3 limbs, RLWE encryption/decryption identity,
and complex slot encoding surjectivity on `N / 2 = 2` slots. -/
public theorem rns_ckks_nonvacuity :
    ∃ (q : Fin 3 → ℕ) (hcop : Pairwise (fun i j ↦ Nat.Coprime (q i) (q j))),
      (∏ i : Fin 3, q i) = 105 ∧
      Function.Bijective (rnsPolyRingEquiv (N := 4) q hcop) ∧
      (∀ s a m e : CkksRing (∏ i : Fin 3, q i) 4,
        ckksDecrypt s (ckksEncrypt s a m e) = m + e) ∧
      Function.Surjective
        (slotDecodeHom (ckksComplexRoots 4 2) (ckksComplexRoots_pow_add_one (by decide))) := by
  have hcop : Pairwise (fun i j : Fin 3 ↦ Nat.Coprime ((![3, 5, 7] : Fin 3 → ℕ) i)
      ((![3, 5, 7] : Fin 3 → ℕ) j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  exact ⟨![3, 5, 7], hcop, by decide, (rnsPolyRingEquiv (N := 4) ![3, 5, 7] hcop).bijective,
    fun s a m e ↦ ckksDecrypt_encrypt s a m e,
    ckksComplexDecode_surjective (N := 4) (by decide)⟩

attribute [nolint defsWithUnderscore]
  negacyclicIdeal NegacyclicRing CkksRing CkksCiphertext.b CkksCiphertext.a CkksCiphertext.add
  CkksCiphertext.ptMul CkksQuadCiphertext.c₀ CkksQuadCiphertext.c₁ CkksQuadCiphertext.c₂
  CkksCiphertext.mulRaw ckksEncrypt ckksDecrypt ckksQuadDecrypt ckksRelinearize slotDecodeHom
  ckksComplexRoots realToComplexQuot realSlotDecodeHom realSlotEquiv ckksRealCanonicalEquiv
  realCanonicalPoly roundPoly ckksEncodeInt ckksEncodePlaintext ckksDecodeScaled negacyclicGalois
  CkksCiphertext.galoisRotate ckksRescaleInt centeredLiftPoly ckksRescaleIntMod rnsZModEquiv
  negacyclicRingEquivPi rnsPolyRingEquiv rnsDropLevel

end Papers.arxiv_2507_07972
