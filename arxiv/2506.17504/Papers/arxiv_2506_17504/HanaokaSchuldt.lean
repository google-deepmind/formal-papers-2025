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

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Papers.arxiv_2506_17504.Defs
public import Papers.arxiv_2506_17504.GroupAssignment
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring

/-!
# Symmetric and Asymmetric Hanaoka–Schuldt Nominative Signature Schemes

Formalization of the original symmetric Hanaoka–Schuldt nominative signature scheme
(`main.tex:361-423`) and the modified asymmetric-pairing Hanaoka–Schuldt scheme
(`main.tex:447-510`) of Nishino, Omote, and Emura (`arXiv:2506.17504`), built directly over
`Cslib.Crypto.PairingGroupFamily` and `Cslib.Crypto.Protocols.SigmaProtocol.linear`.

## Main definitions

* `Papers.arxiv_2506_17504.watersHash` and `watersExp`: additive Waters hash `u₀ + ∑_{m_i=1} u_i`
  and its discrete-logarithm exponent `v₀ + ∑_{m_i=1} v_i`.
* `Papers.arxiv_2506_17504.SymHSSignerPK`, `SymHSNomineePK`, `symHSSignDet`,
  `symHSReceiveCheck`, `symHSReceiveDet`, `symHSConvertDet`, `symHSTkVerify`: original
  symmetric-pairing Hanaoka–Schuldt scheme (`main.tex:361-423`).
* `Papers.arxiv_2506_17504.AsymSignerPK`, `AsymSignerSK`, `AsymNomineePK`, `AsymNomineeSK`,
  `AsymSignMsg`, `AsymSignature`, `AsymToken`, `asymHSScheme`: modified asymmetric-pairing
  Hanaoka–Schuldt scheme (`main.tex:447-510`) instantiating `NominativeSignatureScheme`.
* `Papers.arxiv_2506_17504.asymConfirmSigma` and `asymDisavowSigma`: interactive Sigma
  protocols for `Confirm` and `Disavow` (`main.tex:502-509`) via `SigmaProtocol.linear`.

## Main results

* `Papers.arxiv_2506_17504.symHS_sign_passes_receive`, `symHS_receive_passes_convert`,
  `symHS_convert_passes_tkVerify`: full algebraic correctness of the original symmetric scheme.
* `Papers.arxiv_2506_17504.asymHS_sign_passes_receive`, `asymHS_rerand_preserves_receive`,
  `asymHS_receive_passes_convert`, `asymHS_convert_passes_tkVerify`,
  `asymHS_tkVerify_token_unique`, `asymHS_tkVerify_iff`: full correctness and token uniqueness
  of the modified asymmetric scheme.
* `Papers.arxiv_2506_17504.asymHSScheme_correct`: `NominativeSignatureScheme.Correct` for
  `asymHSScheme`.
* `Papers.arxiv_2506_17504.asymConfirmSigma_complete`, `asymConfirmSigma_specialSoundness`,
  `asymConfirmSigma_specialHVZK`, `asymDisavow_linear_exists_iff`,
  `asymDisavowSigma_complete`, `asymDisavowSigma_specialSoundness`,
  `asymDisavowSigma_specialHVZK`: completeness, special soundness, and special HVZK for
  `Confirm` and `Disavow`.
* `Papers.arxiv_2506_17504.counterexample_product_exponent_fails`,
  `Papers.arxiv_2506_17504.counterexample_receive_delta2_typo_fails`, and
  `Papers.arxiv_2506_17504.counterexample_h2_pkN_pkS_mismatch_fails`: compiling counterexamples
  documenting the literal typographical discrepancies in `main.tex:387, 429, 434, 472, 474`.
-/

public section

namespace Papers.arxiv_2506_17504

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability

/-! ### Waters Hash Function and Exponent Identity -/

/-- Waters hash `F(m) = u₀ + ∑_{i : m i = true} u_i` in additive group notation (corresponding
to `u₀ ∏_{i=1}^ℓ u_i^{m_i}`, `main.tex:369, 377, 455, 462`). -/
@[expose] def watersHash {G : Type*} [AddCommGroup G] {ℓ : ℕ}
    (u0 : G) (u : Fin ℓ → G) (m : Fin ℓ → Bool) : G :=
  u0 + ∑ i : Fin ℓ, if m i then u i else 0

/-- Discrete-logarithm exponent `v₀ + ∑_{i : m i = true} v_i` of the Waters hash in `ZMod q`
(the sum exponent required by `F_N(M_N) = u'₀ ∏ (u'_i)^{M_{N,i}}`). -/
@[expose] def watersExp {q ℓ : ℕ}
    (v0 : ZMod q) (v : Fin ℓ → ZMod q) (m : Fin ℓ → Bool) : ZMod q :=
  v0 + ∑ i : Fin ℓ, if m i then v i else 0

/-- Waters hash exponent identity: if `u₀ = v₀ • g` and `u_i = v_i • g`, then
`watersHash u₀ u m = watersExp v₀ v m • g`. -/
theorem watersHash_of_smul {G : Type*} [AddCommGroup G] {q ℓ : ℕ} [Module (ZMod q) G]
    (g : G) (v0 : ZMod q) (v : Fin ℓ → ZMod q) (m : Fin ℓ → Bool) :
    watersHash (v0 • g) (fun i => v i • g) m = watersExp v0 v m • g := by
  simp only [watersHash, watersExp, add_smul, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases m i <;> simp

/-- Additivity of the Waters hash in its generator vector. -/
theorem watersHash_add {G : Type*} [AddCommGroup G] {ℓ : ℕ}
    (u0₁ u0₂ : G) (u₁ u₂ : Fin ℓ → G) (m : Fin ℓ → Bool) :
    watersHash (u0₁ + u0₂) (fun i => u₁ i + u₂ i) m =
      watersHash u0₁ u₁ m + watersHash u0₂ u₂ m := by
  simp only [watersHash]
  have hsum : (∑ i : Fin ℓ, if m i then u₁ i + u₂ i else 0) =
      (∑ i : Fin ℓ, if m i then u₁ i else 0) + ∑ i : Fin ℓ, if m i then u₂ i else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases m i <;> simp
  rw [hsum]
  abel

/-- Subtracting a constant offset from `v₀` shifts `watersExp` by the same offset. -/
theorem watersExp_sub_const {q ℓ : ℕ} (v0 c : ZMod q) (v : Fin ℓ → ZMod q) (m : Fin ℓ → Bool) :
    watersExp (v0 - c) v m = watersExp v0 v m - c := by
  simp only [watersExp]
  abel

/-- Natural-number cast evaluation of `watersExp`. -/
theorem watersExp_natCast {q ℓ : ℕ} (a0 : ℕ) (a : Fin ℓ → ℕ) (m : Fin ℓ → Bool) :
    watersExp (a0 : ZMod q) (fun i => (a i : ZMod q)) m =
      ((a0 + ∑ i : Fin ℓ, if m i then a i else 0 : ℕ) : ZMod q) := by
  simp only [watersExp, Nat.cast_add, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero]

/-- Explicit 2-bit evaluation of `watersExp`. -/
theorem watersExp_fin_two {q : ℕ} (v0 : ZMod q) (v : Fin 2 → ZMod q) (m : Fin 2 → Bool) :
    watersExp v0 v m =
      v0 + (if m 0 then v 0 else 0) + (if m 1 then v 1 else 0) := by
  simp only [watersExp, Fin.sum_univ_two, add_assoc]

/-! ### Original Symmetric Hanaoka–Schuldt Scheme (`main.tex:361-423`) -/

section SymmetricHS

variable {q ℓ : ℕ} [Fact q.Prime]
  {G GT : Type} [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup GT] [Module (ZMod q) GT]

/-- Signer public key `(g_S, h_S, u_0, ..., u_ℓ)` for the original symmetric Hanaoka–Schuldt
scheme (`main.tex:369`). -/
@[ext] structure SymHSSignerPK (G : Type) (ℓ : ℕ) where
  /-- `g_S = α_S • g`. -/
  gS : G
  /-- Random group element `h_S ∈ G₁`. -/
  hS : G
  /-- Base Waters element `u_0 = v_0 • g`. -/
  u0 : G
  /-- Bit Waters elements `u_i = v_i • g` (`1 ≤ i ≤ ℓ`). -/
  u : Fin ℓ → G

/-- Nominee public key `(g_N, h_N, k, u'_0, ..., u'_ℓ, x_1, x_2)` for the original symmetric
Hanaoka–Schuldt scheme (`main.tex:378`). -/
@[ext] structure SymHSNomineePK (G : Type) (ℓ : ℕ) where
  /-- `g_N = α_N • g`. -/
  gN : G
  /-- Random group element `h_N ∈ G₁`. -/
  hN : G
  /-- Commitment generator `k ∈ G₁`. -/
  k : G
  /-- Base Waters element `u'_0 = v'_0 • g`. -/
  u0' : G
  /-- Bit Waters elements `u'_i = v'_i • g` (`1 ≤ i ≤ ℓ`). -/
  u' : Fin ℓ → G
  /-- `x₁ = y₁⁻¹ • g`. -/
  x1 : G
  /-- `x₂ = y₂⁻¹ • g`. -/
  x2 : G

/-- Nominee secret key `(α_N, v'_0, ..., v'_ℓ, y_1, y_2)` for the original symmetric
Hanaoka–Schuldt scheme (`main.tex:378`), with invertible `y_1, y_2 ∈ (ZMod q)ˣ`. -/
@[ext] structure SymHSNomineeSK (q ℓ : ℕ) where
  /-- Secret exponent `α_N ∈ Z_p`. -/
  alphaN : ZMod q
  /-- Base Waters exponent `v'_0 ∈ Z_p`. -/
  v0' : ZMod q
  /-- Bit Waters exponents `v'_i ∈ Z_p`. -/
  v' : Fin ℓ → ZMod q
  /-- First invertible trapdoor exponent `y_1 ∈ Z_pˣ`. -/
  y1 : (ZMod q)ˣ
  /-- Second invertible trapdoor exponent `y_2 ∈ Z_pˣ`. -/
  y2 : (ZMod q)ˣ

/-- Symmetric signing message `δ = (δ₁, δ₂) ∈ G₁ × G₁` (`main.tex:382`). -/
@[ext] structure SymHSSignMsg (G : Type) where
  /-- `δ₁ = r • g`. -/
  delta1 : G
  /-- `δ₂ = α_S • h_S + r • F_S(M_S)`. -/
  delta2 : G

/-- Symmetric nominative signature `σ = (σ₁, σ₂, σ₃, s) ∈ G₁³ × Z_p` (`main.tex:387`). -/
@[ext] structure SymHSSignature (G : Type) (q : ℕ) where
  /-- `σ₁ = y₁⁻¹ • (δ₁' - r • g)`. -/
  sigma1 : G
  /-- `σ₂ = y₂⁻¹ • (r • g)`. -/
  sigma2 : G
  /-- `σ₃ = δ₂' + α_N • h_N + (v'_0 + ∑ v'_i M_{N,i}) • δ₁'`. -/
  sigma3 : G
  /-- Commitment randomness `s ∈ Z_p`. -/
  s : ZMod q

/-- Symmetric verification token `tk = (tk₁, tk₂) ∈ G₁ × G₁` (`main.tex:398`). -/
@[ext] structure SymHSToken (G : Type) where
  /-- `tk₁ = y₁ • σ₁`. -/
  tk1 : G
  /-- `tk₂ = y₂ • σ₂`. -/
  tk2 : G

/-- Deterministic `Sign` of the original symmetric Hanaoka–Schuldt scheme (`main.tex:381-382`). -/
@[expose] def symHSSignDet (g : G) (pkS : SymHSSignerPK G ℓ) (alphaS : ZMod q)
    (mS : Fin ℓ → Bool) (r : ZMod q) : SymHSSignMsg G where
  delta1 := r • g
  delta2 := alphaS • pkS.hS + r • watersHash pkS.u0 pkS.u mS

/-- `Receive` verification predicate `e(g_S, h_S) + e(δ₁, F_S(M_S)) = e(g, δ₂)`
(`main.tex:386`). -/
@[expose] def symHSReceiveCheck (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (g : G)
    (pkS : SymHSSignerPK G ℓ) (mS : Fin ℓ → Bool) (δ : SymHSSignMsg G) : Prop :=
  e pkS.gS pkS.hS + e δ.delta1 (watersHash pkS.u0 pkS.u mS) = e g δ.delta2

/-- Deterministic `Receive` of the original symmetric Hanaoka–Schuldt scheme (`main.tex:385-387`)
using the sum exponent `watersExp` and consistent hash `H₂(pk_S, σ₁, σ₂, m)`. -/
@[expose] def symHSReceiveDet (g : G) (pkS : SymHSSignerPK G ℓ) (pkN : SymHSNomineePK G ℓ)
    (skN : SymHSNomineeSK q ℓ) (mS : Fin ℓ → Bool)
    (h2 : G → G → ZMod q) (groupBits : G → Fin ℓ → Bool)
    (δ : SymHSSignMsg G) (r r' s : ZMod q) : SymHSSignature G q :=
  let δ1' := δ.delta1 + r' • g
  let δ2' := δ.delta2 + r' • watersHash pkS.u0 pkS.u mS
  let σ1 := (skN.y1⁻¹ : ZMod q) • (δ1' - r • g)
  let σ2 := (skN.y2⁻¹ : ZMod q) • (r • g)
  let t := h2 σ1 σ2
  let mN := groupBits (t • g + s • pkN.k)
  let σ3 := δ2' + skN.alphaN • pkN.hN + watersExp skN.v0' skN.v' mN • δ1'
  ⟨σ1, σ2, σ3, s⟩

/-- `Convert` verification predicate (`main.tex:392-397`). -/
@[expose] def symHSConvertCheck (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (g : G)
    (pkS : SymHSSignerPK G ℓ) (pkN : SymHSNomineePK G ℓ) (skN : SymHSNomineeSK q ℓ)
    (mS : Fin ℓ → Bool) (h2 : G → G → ZMod q) (groupBits : G → Fin ℓ → Bool)
    (σ : SymHSSignature G q) : Prop :=
  let mN := groupBits (h2 σ.sigma1 σ.sigma2 • g + σ.s • pkN.k)
  e g σ.sigma3 = e pkS.gS pkS.hS + e pkN.gN pkN.hN +
    e ((skN.y1 : ZMod q) • σ.sigma1 + (skN.y2 : ZMod q) • σ.sigma2)
      (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN)

/-- `TkVerify` verification predicate (`main.tex:404-411`). -/
@[expose] def symHSTkVerifyProp (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (g : G)
    (pkS : SymHSSignerPK G ℓ) (pkN : SymHSNomineePK G ℓ)
    (mS : Fin ℓ → Bool) (h2 : G → G → ZMod q) (groupBits : G → Fin ℓ → Bool)
    (σ : SymHSSignature G q) (tk : SymHSToken G) : Prop :=
  let mN := groupBits (h2 σ.sigma1 σ.sigma2 • g + σ.s • pkN.k)
  e σ.sigma1 g = e tk.tk1 pkN.x1 ∧
  e σ.sigma2 g = e tk.tk2 pkN.x2 ∧
  e g σ.sigma3 = e pkS.gS pkS.hS + e pkN.gN pkN.hN +
    e (tk.tk1 + tk.tk2) (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN)

/-- Honest symmetric `Sign` output passes `symHSReceiveCheck` (`main.tex:382, 386`). -/
theorem symHS_sign_passes_receive (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (g : G)
    (pkS : SymHSSignerPK G ℓ) (alphaS : ZMod q) (hgS : pkS.gS = alphaS • g)
    (mS : Fin ℓ → Bool) (r : ZMod q) :
    symHSReceiveCheck e g pkS mS (symHSSignDet g pkS alphaS mS r) := by
  simp only [symHSReceiveCheck, symHSSignDet, hgS, map_add, map_smul, LinearMap.smul_apply]

/-- Honest symmetric `Receive` output passes `symHSConvertCheck` (`main.tex:387, 392-397`),
assuming `e` is symmetric (`∀ x y, e x y = e y x`). -/
theorem symHS_receive_passes_convert (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (hsym : ∀ x y, e x y = e y x) (g : G)
    (pkS : SymHSSignerPK G ℓ) (pkN : SymHSNomineePK G ℓ) (skN : SymHSNomineeSK q ℓ)
    (hgN : pkN.gN = skN.alphaN • g)
    (hu0' : pkN.u0' = skN.v0' • g) (hu' : ∀ i, pkN.u' i = skN.v' i • g)
    (mS : Fin ℓ → Bool) (h2 : G → G → ZMod q) (groupBits : G → Fin ℓ → Bool)
    (δ : SymHSSignMsg G) (hδ : symHSReceiveCheck e g pkS mS δ) (r r' s : ZMod q) :
    symHSConvertCheck e g pkS pkN skN mS h2 groupBits
      (symHSReceiveDet g pkS pkN skN mS h2 groupBits δ r r' s) := by
  dsimp only [symHSConvertCheck, symHSReceiveDet]
  set δ1' := δ.delta1 + r' • g
  set mN := groupBits (h2 ((skN.y1⁻¹ : ZMod q) • (δ1' - r • g))
    ((skN.y2⁻¹ : ZMod q) • (r • g)) • g + s • pkN.k)
  have hcomb : (skN.y1 : ZMod q) • ((skN.y1⁻¹ : ZMod q) • (δ1' - r • g)) +
      (skN.y2 : ZMod q) • ((skN.y2⁻¹ : ZMod q) • (r • g)) = δ1' := by
    rw [smul_smul, smul_smul, mul_inv_cancel₀ skN.y1.ne_zero, mul_inv_cancel₀ skN.y2.ne_zero,
      one_smul, one_smul, sub_add_cancel]
  rw [hcomb]
  have hFN : watersHash pkN.u0' pkN.u' mN = watersExp skN.v0' skN.v' mN • g := by
    have hfun : pkN.u' = fun i => skN.v' i • g := funext hu'
    rw [hu0', hfun]
    exact watersHash_of_smul g skN.v0' skN.v' mN
  rw [hFN]
  have hδ1' : e δ1' (watersHash pkS.u0 pkS.u mS) =
      e δ.delta1 (watersHash pkS.u0 pkS.u mS) + r' • e g (watersHash pkS.u0 pkS.u mS) := by
    simp only [δ1', map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hterm3 : e g (watersExp skN.v0' skN.v' mN • δ1') =
      e δ1' (watersExp skN.v0' skN.v' mN • g) := by
    rw [map_smul, map_smul, hsym g δ1']
  have hterm2 : e g (skN.alphaN • pkN.hN) = e pkN.gN pkN.hN := by
    rw [hgN, map_smul, map_smul, LinearMap.smul_apply]
  have hsplit : e g (δ.delta2 + r' • watersHash pkS.u0 pkS.u mS + skN.alphaN • pkN.hN +
        watersExp skN.v0' skN.v' mN • δ1') =
      e g δ.delta2 + r' • e g (watersHash pkS.u0 pkS.u mS) +
        e g (skN.alphaN • pkN.hN) + e g (watersExp skN.v0' skN.v' mN • δ1') := by
    simp only [map_add, map_smul]
  rw [hsplit, hterm2, hterm3, ← hδ, map_add (e δ1'), hδ1']
  abel

/-- Honest symmetric `Convert` token `(y₁ • σ₁, y₂ • σ₂)` passes `symHSTkVerifyProp`
(`main.tex:398, 404-411`). -/
theorem symHS_convert_passes_tkVerify (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (g : G)
    (pkS : SymHSSignerPK G ℓ) (pkN : SymHSNomineePK G ℓ) (skN : SymHSNomineeSK q ℓ)
    (hx1 : pkN.x1 = (skN.y1⁻¹ : ZMod q) • g) (hx2 : pkN.x2 = (skN.y2⁻¹ : ZMod q) • g)
    (mS : Fin ℓ → Bool) (h2 : G → G → ZMod q) (groupBits : G → Fin ℓ → Bool)
    (σ : SymHSSignature G q)
    (hconv : symHSConvertCheck e g pkS pkN skN mS h2 groupBits σ) :
    symHSTkVerifyProp e g pkS pkN mS h2 groupBits σ
      ⟨(skN.y1 : ZMod q) • σ.sigma1, (skN.y2 : ZMod q) • σ.sigma2⟩ := by
  refine ⟨?_, ?_, hconv⟩
  · dsimp only
    rw [hx1, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      inv_mul_cancel₀ skN.y1.ne_zero, one_smul]
  · dsimp only
    rw [hx2, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
      inv_mul_cancel₀ skN.y2.ne_zero, one_smul]

end SymmetricHS

/-! ### Modified Asymmetric Hanaoka–Schuldt Scheme (`main.tex:447-510`) -/

section AsymmetricHS

variable (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)

/-- Signer public key `(g_S, h_S, u_0, ..., u_ℓ) ∈ G₁ × G₂^{ℓ+2}` for the modified asymmetric
Hanaoka–Schuldt scheme (`main.tex:455`). -/
@[ext] structure AsymSignerPK where
  /-- `g_S = α_S • g₁ ∈ G₁`. -/
  gS : P.G₀.Carrier d
  /-- Random element `h_S ∈ G₂`. -/
  hS : P.G₁.Carrier d
  /-- Base Waters element `u_0 = v_0 • g₂ ∈ G₂`. -/
  u0 : P.G₁.Carrier d
  /-- Bit Waters elements `u_i = v_i • g₂ ∈ G₂`. -/
  u : Fin ℓ → P.G₁.Carrier d

/-- Signer secret key `(α_S, h_S, u_0, ..., u_ℓ)` (`main.tex:455`), retaining the public Waters
parameters so `Sign` conforms directly to Definition 1 (`sign par pkN m skS`). -/
@[ext] structure AsymSignerSK where
  /-- Signer secret exponent `α_S ∈ Z_p`. -/
  alphaS : ZMod (P.G₀.order d)
  /-- Public `h_S ∈ G₂`. -/
  hS : P.G₁.Carrier d
  /-- Public `u_0 ∈ G₂`. -/
  u0 : P.G₁.Carrier d
  /-- Public `u_i ∈ G₂`. -/
  u : Fin ℓ → P.G₁.Carrier d

/-- Nominee public key `(g_N, h_N, k, u'_0, ..., u'_ℓ, x_1, x_2) ∈ G₁ × G₂^{ℓ+5}` for the
modified asymmetric Hanaoka–Schuldt scheme (`main.tex:463`). -/
@[ext] structure AsymNomineePK where
  /-- `g_N = α_N • g₁ ∈ G₁`. -/
  gN : P.G₀.Carrier d
  /-- Random element `h_N ∈ G₂`. -/
  hN : P.G₁.Carrier d
  /-- Commitment base `k ∈ G₂`. -/
  k : P.G₁.Carrier d
  /-- Base Waters element `u'_0 = v'_0 • g₂ ∈ G₂`. -/
  u0' : P.G₁.Carrier d
  /-- Bit Waters elements `u'_i = v'_i • g₂ ∈ G₂`. -/
  u' : Fin ℓ → P.G₁.Carrier d
  /-- `x₁ = y₁⁻¹ • g₂ ∈ G₂`. -/
  x1 : P.G₁.Carrier d
  /-- `x₂ = y₂⁻¹ • g₂ ∈ G₂`. -/
  x2 : P.G₁.Carrier d

/-- Nominee secret key `(α_N, v'_0, ..., v'_ℓ, y_1, y_2)` together with `(h_N, k)`
(`main.tex:463`), with invertible `y_1, y_2 ∈ (ZMod p)ˣ`. -/
@[ext] structure AsymNomineeSK where
  /-- Nominee secret exponent `α_N ∈ Z_p`. -/
  alphaN : ZMod (P.G₀.order d)
  /-- Base Waters exponent `v'_0 ∈ Z_p`. -/
  v0' : ZMod (P.G₀.order d)
  /-- Bit Waters exponents `v'_i ∈ Z_p`. -/
  v' : Fin ℓ → ZMod (P.G₀.order d)
  /-- First invertible trapdoor exponent `y_1 ∈ Z_pˣ`. -/
  y1 : (ZMod (P.G₀.order d))ˣ
  /-- Second invertible trapdoor exponent `y_2 ∈ Z_pˣ`. -/
  y2 : (ZMod (P.G₀.order d))ˣ
  /-- Nominee's `h_N ∈ G₂`. -/
  hN : P.G₁.Carrier d
  /-- Nominee's `k ∈ G₂`. -/
  k : P.G₁.Carrier d

/-- Signer public key determined by a signer secret key. -/
@[expose] def AsymSignerSK.toPK {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (skS : AsymSignerSK P d ℓ) : AsymSignerPK P d ℓ where
  gS := skS.alphaS • P.G₀.generator d
  hS := skS.hS
  u0 := skS.u0
  u := skS.u

/-- Base generator `u₀` of `skS.toPK`. -/
theorem AsymSignerSK.toPK_u0 {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (skS : AsymSignerSK P d ℓ) : skS.toPK.u0 = skS.u0 := rfl

/-- Message-bit generators `u` of `skS.toPK`. -/
theorem AsymSignerSK.toPK_u {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (skS : AsymSignerSK P d ℓ) : skS.toPK.u = skS.u := rfl

/-- Nominee public key determined by a nominee secret key (`main.tex:459-463`). -/
@[expose] def AsymNomineeSK.toPK {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (skN : AsymNomineeSK P d ℓ) : AsymNomineePK P d ℓ where
  gN := skN.alphaN • P.G₀.generator d
  hN := skN.hN
  k := skN.k
  u0' := skN.v0' • P.G₁.generator d
  u' := fun i => skN.v' i • P.G₁.generator d
  x1 := (skN.y1⁻¹ : ZMod (P.G₀.order d)) • P.G₁.generator d
  x2 := (skN.y2⁻¹ : ZMod (P.G₀.order d)) • P.G₁.generator d

/-- Nominee public key component `g_N = α_N • g₁`. -/
theorem AsymNomineeSK.toPK_gN {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (skN : AsymNomineeSK P d ℓ) : skN.toPK.gN = skN.alphaN • P.G₀.generator d := rfl

/-- Nominee public key component `h_N`. -/
theorem AsymNomineeSK.toPK_hN {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    (skN : AsymNomineeSK P d ℓ) : skN.toPK.hN = skN.hN := rfl

/-- Modified signing message `δ = (δ₁, δ₂, δ₃) ∈ G₁ × G₂ × G₂` (`main.tex:434, 468`). -/
@[ext] structure AsymSignMsg (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- `δ₁ = r • g₁ ∈ G₁`. -/
  delta1 : P.G₀.Carrier d
  /-- Duplicated `δ₂ = r • g₂ ∈ G₂`. -/
  delta2 : P.G₁.Carrier d
  /-- `δ₃ = α_S • h_S + r • F_S(M_S) ∈ G₂`. -/
  delta3 : P.G₁.Carrier d

/-- Modified nominative signature `σ = (σ₁, σ₂, σ₃, s) ∈ G₁ × G₁ × G₂ × Z_p`
(`main.tex:474`). -/
@[ext] structure AsymSignature (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- `σ₁ = y₁⁻¹ • (δ₁' - r • g₁) ∈ G₁`. -/
  sigma1 : P.G₀.Carrier d
  /-- `σ₂ = y₂⁻¹ • (r • g₁) ∈ G₁`. -/
  sigma2 : P.G₀.Carrier d
  /-- `σ₃ = δ₃' + α_N • h_N + (v'_0 + ∑ v'_i M_{N,i}) • δ₂' ∈ G₂`. -/
  sigma3 : P.G₁.Carrier d
  /-- Commitment randomness `s ∈ Z_p`. -/
  s : ZMod (P.G₀.order d)

/-- Modified verification token `tk = (tk₁, tk₂) ∈ G₁ × G₁` (`main.tex:485`). -/
@[ext] structure AsymToken (P : PairingGroupFamily) (d : P.G₀.Desc) where
  /-- `tk₁ = y₁ • σ₁ ∈ G₁`. -/
  tk1 : P.G₀.Carrier d
  /-- `tk₂ = y₂ • σ₂ ∈ G₁`. -/
  tk2 : P.G₀.Carrier d

/-- Hash functions `H₁`, `H₂` and `G₂`-to-bits encoder for the modified asymmetric
Hanaoka–Schuldt scheme (`main.tex:451, 474, 478, 490`). Note that `H₂` omits `σ₃` to avoid the
circular dependency in `Receive` (`main.tex:474`) and consistently hashes `pk_S` across
`Receive`, `Convert`, `TkVerify`, and `Confirm` (see `## Formalization Notes`). -/
structure AsymHashParams (Msg : Type) where
  /-- Collision-resistant hash `H₁(pk_N ‖ m) ∈ {0, 1}^ℓ`. -/
  H1 : AsymNomineePK P d ℓ → Msg → (Fin ℓ → Bool)
  /-- Collision-resistant hash `H₂(pk_S ‖ σ₁ ‖ σ₂ ‖ m) ∈ Z_p`. -/
  H2 : AsymSignerPK P d ℓ → P.G₀.Carrier d → P.G₀.Carrier d → Msg → ZMod (P.G₀.order d)
  /-- Bit representation `M_N ∈ G₂ ↦ (M_{N,1}, ..., M_{N,ℓ}) ∈ {0, 1}^ℓ`. -/
  groupBits : P.G₁.Carrier d → (Fin ℓ → Bool)

variable {P d ℓ}

/-- Deterministic `Sign` of the modified asymmetric Hanaoka–Schuldt scheme (`main.tex:466-468`). -/
@[expose] def asymHSSignDet {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkN : AsymNomineePK P d ℓ) (m : Msg) (skS : AsymSignerSK P d ℓ)
    (r : ZMod (P.G₀.order d)) : AsymSignMsg P d :=
  let mS := hp.H1 pkN m
  ⟨r • P.G₀.generator d, r • P.G₁.generator d,
    skS.alphaS • skS.hS + r • watersHash skS.u0 skS.u mS⟩

/-- Re-randomization of `δ = (δ₁, δ₂, δ₃)` by `r' : ZMod p` inside `Receive`
(`main.tex:473-474`). -/
@[expose] def asymHSRerand (pkS : AsymSignerPK P d ℓ) (mS : Fin ℓ → Bool)
    (δ : AsymSignMsg P d) (r' : ZMod (P.G₀.order d)) : AsymSignMsg P d where
  delta1 := δ.delta1 + r' • P.G₀.generator d
  delta2 := δ.delta2 + r' • P.G₁.generator d
  delta3 := δ.delta3 + r' • watersHash pkS.u0 pkS.u mS

/-- Both pairing equations checked by `Receive` (`main.tex:436, 439, 472`, using `δ₃` in the
first check as in `main.tex:436`). -/
@[expose] def asymHSReceiveCheck {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (δ : AsymSignMsg P d) : Prop :=
  let mS := hp.H1 pkN m
  P.pair d pkS.gS pkS.hS + P.pair d δ.delta1 (watersHash pkS.u0 pkS.u mS) =
    P.pair d (P.G₀.generator d) δ.delta3 ∧
  P.pair d δ.delta1 (P.G₁.generator d) = P.pair d (P.G₀.generator d) δ.delta2

/-- Decidable Boolean form of `asymHSReceiveCheck`. -/
@[expose] def asymHSReceiveCheckBool {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (δ : AsymSignMsg P d) : Bool :=
  let mS := hp.H1 pkN m
  decide (P.pair d pkS.gS pkS.hS + P.pair d δ.delta1 (watersHash pkS.u0 pkS.u mS) =
      P.pair d (P.G₀.generator d) δ.delta3) &&
  decide (P.pair d δ.delta1 (P.G₁.generator d) = P.pair d (P.G₀.generator d) δ.delta2)

/-- `asymHSReceiveCheckBool` reflects `asymHSReceiveCheck`. -/
theorem asymHSReceiveCheckBool_eq_true_iff {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg) (δ : AsymSignMsg P d) :
    asymHSReceiveCheckBool hp pkS pkN m δ = true ↔ asymHSReceiveCheck hp pkS pkN m δ := by
  simp [asymHSReceiveCheckBool, asymHSReceiveCheck]

/-- Deterministic body of `Receive` (`main.tex:473-474`) using the sum exponent `watersExp`
and consistent hash `H₂(pk_S, σ₁, σ₂, m)`. -/
@[expose] def asymHSReceiveDet {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (m : Msg) (δ : AsymSignMsg P d) (skN : AsymNomineeSK P d ℓ)
    (r r' s : ZMod (P.G₀.order d)) : AsymSignature P d :=
  let pkN := skN.toPK
  let mS := hp.H1 pkN m
  let δ' := asymHSRerand pkS mS δ r'
  let σ1 := (skN.y1⁻¹ : ZMod (P.G₀.order d)) • (δ'.delta1 - r • P.G₀.generator d)
  let σ2 := (skN.y2⁻¹ : ZMod (P.G₀.order d)) • (r • P.G₀.generator d)
  let t := hp.H2 pkS σ1 σ2 m
  let mN := hp.groupBits (t • P.G₁.generator d + s • skN.k)
  let σ3 := δ'.delta3 + skN.alphaN • skN.hN + watersExp skN.v0' skN.v' mN • δ'.delta2
  ⟨σ1, σ2, σ3, s⟩

/-- `Convert` verification equation (`main.tex:480-484`). -/
@[expose] def asymHSConvertCheck {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (m : Msg) (σ : AsymSignature P d)
    (skN : AsymNomineeSK P d ℓ) : Prop :=
  let pkN := skN.toPK
  let mS := hp.H1 pkN m
  let t := hp.H2 pkS σ.sigma1 σ.sigma2 m
  let mN := hp.groupBits (t • P.G₁.generator d + σ.s • pkN.k)
  P.pair d (P.G₀.generator d) σ.sigma3 =
    P.pair d pkS.gS pkS.hS + P.pair d pkN.gN pkN.hN +
      P.pair d ((skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1 +
                (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2)
        (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN)

/-- Characterization of `asymHSConvertCheck` as the asymmetric pairing equation
(`main.tex:480-484`). -/
theorem asymHSConvertCheck_iff {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (m : Msg) (σ : AsymSignature P d)
    (skN : AsymNomineeSK P d ℓ) :
    asymHSConvertCheck hp pkS m σ skN ↔
      let pkN := skN.toPK
      let mS := hp.H1 pkN m
      let t := hp.H2 pkS σ.sigma1 σ.sigma2 m
      let mN := hp.groupBits (t • P.G₁.generator d + σ.s • pkN.k)
      P.pair d (P.G₀.generator d) σ.sigma3 =
        P.pair d pkS.gS pkS.hS + P.pair d pkN.gN pkN.hN +
          P.pair d ((skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1 +
                    (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2)
            (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN) :=
  Iff.rfl

/-- Explicit closed form for composing `asymHSSignDet` with `asymHSReceiveDet`: the resulting
nominative signature components depend only on the sum `r0 + r'` and `r`. -/
theorem asymHSReceiveDet_of_signDet {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (skS : AsymSignerSK P d ℓ) (skN : AsymNomineeSK P d ℓ) (m : Msg)
    (r0 r r' s : ZMod (P.G₀.order d)) :
    let σ1 := (r0 + r' - r) • ((skN.y1⁻¹ : ZMod (P.G₀.order d)) • P.G₀.generator d)
    let σ2 := r • ((skN.y2⁻¹ : ZMod (P.G₀.order d)) • P.G₀.generator d)
    let mS := hp.H1 skN.toPK m
    let mN := hp.groupBits (hp.H2 skS.toPK σ1 σ2 m • P.G₁.generator d + s • skN.k)
    asymHSReceiveDet hp skS.toPK m (asymHSSignDet hp skN.toPK m skS r0) skN r r' s =
      ⟨σ1, σ2,
       skS.alphaS • skS.hS + (r0 + r') • watersHash skS.u0 skS.u mS +
         skN.alphaN • skN.hN + watersExp skN.v0' skN.v' mN • ((r0 + r') • P.G₁.generator d),
       s⟩ := by
  intro σ1 σ2 mS mN
  have hσ1 : (skN.y1⁻¹ : ZMod (P.G₀.order d)) •
      ((r0 • P.G₀.generator d + r' • P.G₀.generator d) - r • P.G₀.generator d) = σ1 := by
    dsimp only [σ1]
    rw [← add_smul, ← sub_smul, smul_smul, smul_smul, mul_comm]
  have hσ2 : (skN.y2⁻¹ : ZMod (P.G₀.order d)) • (r • P.G₀.generator d) = σ2 := by
    dsimp only [σ2]
    rw [smul_smul, smul_smul, mul_comm]
  ext
  · exact hσ1
  · exact hσ2
  · dsimp only [asymHSReceiveDet, asymHSSignDet, asymHSRerand, AsymSignerSK.toPK_u0,
      AsymSignerSK.toPK_u]
    rw [hσ1, hσ2, ← add_smul r0 r' (P.G₁.generator d)]
    have hadd : r0 • watersHash skS.u0 skS.u mS + r' • watersHash skS.u0 skS.u mS =
        (r0 + r') • watersHash skS.u0 skS.u mS := (add_smul _ _ _).symm
    calc skS.alphaS • skS.hS + r0 • watersHash skS.u0 skS.u mS +
          r' • watersHash skS.u0 skS.u mS + skN.alphaN • skN.hN +
          watersExp skN.v0' skN.v' mN • ((r0 + r') • P.G₁.generator d)
        = skS.alphaS • skS.hS +
          (r0 • watersHash skS.u0 skS.u mS + r' • watersHash skS.u0 skS.u mS) +
          skN.alphaN • skN.hN +
          watersExp skN.v0' skN.v' mN • ((r0 + r') • P.G₁.generator d) := by abel
      _ = _ := by rw [hadd]
  · rfl

/-- Deterministic `Convert` algorithm (`main.tex:477-485`). -/
@[expose] def asymHSConvertDet {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (m : Msg) (σ : AsymSignature P d)
    (skN : AsymNomineeSK P d ℓ) : Option (AsymToken P d) :=
  let pkN := skN.toPK
  let mS := hp.H1 pkN m
  let t := hp.H2 pkS σ.sigma1 σ.sigma2 m
  let mN := hp.groupBits (t • P.G₁.generator d + σ.s • pkN.k)
  if P.pair d (P.G₀.generator d) σ.sigma3 =
      P.pair d pkS.gS pkS.hS + P.pair d pkN.gN pkN.hN +
        P.pair d ((skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1 +
                  (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2)
          (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN) then
    some ⟨(skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1,
          (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2⟩
  else
    none

/-- `TkVerify` verification algorithm (`main.tex:488-499`). -/
@[expose] def asymHSTkVerify {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (σ : AsymSignature P d) (tk : AsymToken P d) : Bool :=
  let mS := hp.H1 pkN m
  let t := hp.H2 pkS σ.sigma1 σ.sigma2 m
  let mN := hp.groupBits (t • P.G₁.generator d + σ.s • pkN.k)
  decide (P.pair d σ.sigma1 (P.G₁.generator d) = P.pair d tk.tk1 pkN.x1) &&
  decide (P.pair d σ.sigma2 (P.G₁.generator d) = P.pair d tk.tk2 pkN.x2) &&
  decide (P.pair d (P.G₀.generator d) σ.sigma3 =
    P.pair d pkS.gS pkS.hS + P.pair d pkN.gN pkN.hN +
      P.pair d (tk.tk1 + tk.tk2) (watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN))

/-- Pairing values `(e₁, e₂, e₃, e₄)` used by `Confirm` and `Disavow` (`main.tex:503`). -/
@[expose] def asymConfirmPairings {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (σ : AsymSignature P d) :
    P.GT.Carrier d × P.GT.Carrier d × P.GT.Carrier d × P.GT.Carrier d :=
  let mS := hp.H1 pkN m
  let t := hp.H2 pkS σ.sigma1 σ.sigma2 m
  let mN := hp.groupBits (t • P.G₁.generator d + σ.s • pkN.k)
  let fSN := watersHash pkS.u0 pkS.u mS + watersHash pkN.u0' pkN.u' mN
  (P.pair d (P.G₀.generator d) σ.sigma3,
   P.pair d pkS.gS pkS.hS + P.pair d pkN.gN pkN.hN,
   P.pair d σ.sigma1 fSN,
   P.pair d σ.sigma2 fSN)

/-- `Confirm` ZKPK relation (`main.tex:504`):
`y₁ • x₁ = g₂ ∧ y₂ • x₂ = g₂ ∧ e₁ = e₂ + y₁ • e₃ + y₂ • e₄`. -/
@[expose] def asymConfirmRel {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (σ : AsymSignature P d) (y1 y2 : ZMod (P.G₀.order d)) : Prop :=
  let (e1, e2, e3, e4) := asymConfirmPairings hp pkS pkN m σ
  y1 • pkN.x1 = P.G₁.generator d ∧
  y2 • pkN.x2 = P.G₁.generator d ∧
  e1 = e2 + y1 • e3 + y2 • e4

/-- `Disavow` ZKPK relation (`main.tex:508`):
`y₁ • x₁ = g₂ ∧ y₂ • x₂ = g₂ ∧ e₁ ≠ e₂ + y₁ • e₃ + y₂ • e₄`. -/
@[expose] def asymDisavowRel {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (σ : AsymSignature P d) (y1 y2 : ZMod (P.G₀.order d)) : Prop :=
  let (e1, e2, e3, e4) := asymConfirmPairings hp pkS pkN m σ
  y1 • pkN.x1 = P.G₁.generator d ∧
  y2 • pkN.x2 = P.G₁.generator d ∧
  e1 ≠ e2 + y1 • e3 + y2 • e4

/-! ### Correctness, Re-randomization, and Token Uniqueness (`main.tex:436-509`) -/

/-- Honest modified `Sign` output passes both `Receive` pairing checks
(`main.tex:436, 439, 467-468`). -/
theorem asymHS_sign_passes_receive {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (skS : AsymSignerSK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (r : ZMod (P.G₀.order d)) :
    asymHSReceiveCheck hp skS.toPK pkN m (asymHSSignDet hp pkN m skS r) := by
  refine ⟨?_, ?_⟩
  · simp only [asymHSSignDet, AsymSignerSK.toPK, map_add, map_smul, LinearMap.smul_apply]
  · exact (pair_eq_iff_same_dlog P d _ _).mpr ⟨r, rfl, rfl⟩

/-- Re-randomization inside `Receive` (`main.tex:473-474`) preserves both `Receive` pairing
checks. -/
theorem asymHS_rerand_preserves_receive {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (pkN : AsymNomineePK P d ℓ) (m : Msg)
    (δ : AsymSignMsg P d) (hδ : asymHSReceiveCheck hp pkS pkN m δ)
    (r' : ZMod (P.G₀.order d)) :
    asymHSReceiveCheck hp pkS pkN m (asymHSRerand pkS (hp.H1 pkN m) δ r') := by
  rcases hδ with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · simp only [asymHSRerand, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [← add_assoc, h1]
  · obtain ⟨ρ, hρ1, hρ2⟩ := (pair_eq_iff_same_dlog P d _ _).mp h2
    refine (pair_eq_iff_same_dlog P d _ _).mpr ⟨ρ + r', ?_, ?_⟩
    · simp only [asymHSRerand, hρ1, add_smul]
    · simp only [asymHSRerand, hρ2, add_smul]

/-- Honest modified `Receive` output from any valid `δ` satisfies `asymHSConvertCheck`
(`main.tex:472-485`). -/
theorem asymHS_receive_passes_convert {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (skN : AsymNomineeSK P d ℓ) (m : Msg)
    (δ : AsymSignMsg P d) (hδ : asymHSReceiveCheck hp pkS skN.toPK m δ)
    (r r' s : ZMod (P.G₀.order d)) :
    asymHSConvertCheck hp pkS m (asymHSReceiveDet hp pkS m δ skN r r' s) skN := by
  have hδ' := asymHS_rerand_preserves_receive hp pkS skN.toPK m δ hδ r'
  rcases hδ' with ⟨h1, h2⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := (pair_eq_iff_same_dlog P d _ _).mp h2
  dsimp only [asymHSConvertCheck, asymHSReceiveDet]
  set δ' := asymHSRerand pkS (hp.H1 skN.toPK m) δ r'
  set mS := hp.H1 skN.toPK m
  set σ1 := (skN.y1⁻¹ : ZMod (P.G₀.order d)) • (δ'.delta1 - r • P.G₀.generator d)
  set σ2 := (skN.y2⁻¹ : ZMod (P.G₀.order d)) • (r • P.G₀.generator d)
  set mN := hp.groupBits (hp.H2 pkS σ1 σ2 m • P.G₁.generator d + s • skN.k)
  have hcomb : (skN.y1 : ZMod (P.G₀.order d)) • σ1 + (skN.y2 : ZMod (P.G₀.order d)) • σ2 =
      δ'.delta1 := by
    dsimp only [σ1, σ2]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ skN.y1.ne_zero, mul_inv_cancel₀ skN.y2.ne_zero,
      one_smul, one_smul, sub_add_cancel]
  have hk_eq : skN.toPK.k = skN.k := rfl
  rw [hcomb, hk_eq]
  have hFN : watersHash skN.toPK.u0' skN.toPK.u' mN =
      watersExp skN.v0' skN.v' mN • P.G₁.generator d :=
    watersHash_of_smul (P.G₁.generator d) skN.v0' skN.v' mN
  have hterm3 :
      P.pair d (P.G₀.generator d) (watersExp skN.v0' skN.v' mN • δ'.delta2) =
        P.pair d δ'.delta1 (watersHash skN.toPK.u0' skN.toPK.u' mN) := by
    rw [hFN, hρ1, hρ2, smul_smul]
    have hL : P.pair d (P.G₀.generator d)
        ((watersExp skN.v0' skN.v' mN * ρ) • P.G₁.generator d) =
        (watersExp skN.v0' skN.v' mN * ρ) • P.GT.generator d := by
      simpa only [one_smul, one_mul] using
        P.pair_smul_generator_smul_generator (d := d) 1 (watersExp skN.v0' skN.v' mN * ρ)
    have hR : P.pair d (ρ • P.G₀.generator d)
        (watersExp skN.v0' skN.v' mN • P.G₁.generator d) =
        (ρ * watersExp skN.v0' skN.v' mN) • P.GT.generator d :=
      P.pair_smul_generator_smul_generator (d := d) ρ (watersExp skN.v0' skN.v' mN)
    rw [hL, hR, mul_comm]
  have hterm2 : P.pair d (P.G₀.generator d) (skN.alphaN • skN.hN) =
      P.pair d skN.toPK.gN skN.toPK.hN := by
    simp only [AsymNomineeSK.toPK, map_smul, LinearMap.smul_apply]
  have hpair_add : P.pair d δ'.delta1 (watersHash pkS.u0 pkS.u mS +
        watersHash skN.toPK.u0' skN.toPK.u' mN) =
      P.pair d δ'.delta1 (watersHash pkS.u0 pkS.u mS) +
        P.pair d δ'.delta1 (watersHash skN.toPK.u0' skN.toPK.u' mN) :=
    map_add (P.pair d δ'.delta1) _ _
  have hlhs : P.pair d (P.G₀.generator d)
      (δ'.delta3 + skN.alphaN • skN.hN + watersExp skN.v0' skN.v' mN • δ'.delta2) =
      P.pair d (P.G₀.generator d) δ'.delta3 +
      P.pair d (P.G₀.generator d) (skN.alphaN • skN.hN) +
      P.pair d (P.G₀.generator d) (watersExp skN.v0' skN.v' mN • δ'.delta2) := by
    simp only [map_add]
  rw [hlhs, hterm2, hterm3, ← h1, hpair_add]
  abel

/-- `Convert` succeeds with `some (y₁ • σ₁, y₂ • σ₂)` iff `asymHSConvertCheck` holds. -/
theorem asymHSConvertDet_eq_some_iff {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (m : Msg) (σ : AsymSignature P d)
    (skN : AsymNomineeSK P d ℓ) :
    asymHSConvertDet hp pkS m σ skN =
      some ⟨(skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1,
            (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2⟩ ↔
      asymHSConvertCheck hp pkS m σ skN := by
  simp [asymHSConvertDet, asymHSConvertCheck]

/-- **Token uniqueness** (`main.tex:493-494`): for well-formed nominee keys `x₁ = y₁⁻¹ • g₂`
and `x₂ = y₂⁻¹ • g₂`, the first two `TkVerify` pairing equations uniquely determine the token
`tk = (y₁ • σ₁, y₂ • σ₂)`. -/
theorem asymHS_tkVerify_token_unique (skN : AsymNomineeSK P d ℓ)
    (σ : AsymSignature P d) (tk : AsymToken P d) :
    (P.pair d σ.sigma1 (P.G₁.generator d) = P.pair d tk.tk1 skN.toPK.x1 ∧
     P.pair d σ.sigma2 (P.G₁.generator d) = P.pair d tk.tk2 skN.toPK.x2) ↔
    tk = ⟨(skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1,
          (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2⟩ := by
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : P.pair d σ.sigma1 (P.G₁.generator d) =
        P.pair d ((skN.y1⁻¹ : ZMod (P.G₀.order d)) • tk.tk1) (P.G₁.generator d) := by
      simpa only [AsymNomineeSK.toPK, map_smul, LinearMap.smul_apply] using h1
    have h2' : P.pair d σ.sigma2 (P.G₁.generator d) =
        P.pair d ((skN.y2⁻¹ : ZMod (P.G₀.order d)) • tk.tk2) (P.G₁.generator d) := by
      simpa only [AsymNomineeSK.toPK, map_smul, LinearMap.smul_apply] using h2
    have hσ1 : σ.sigma1 = (skN.y1⁻¹ : ZMod (P.G₀.order d)) • tk.tk1 :=
      pair_right_generator_injective P d h1'
    have hσ2 : σ.sigma2 = (skN.y2⁻¹ : ZMod (P.G₀.order d)) • tk.tk2 :=
      pair_right_generator_injective P d h2'
    ext
    · dsimp only
      rw [hσ1, smul_smul, mul_inv_cancel₀ skN.y1.ne_zero, one_smul]
    · dsimp only
      rw [hσ2, smul_smul, mul_inv_cancel₀ skN.y2.ne_zero, one_smul]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp only [AsymNomineeSK.toPK, map_smul, LinearMap.smul_apply, smul_smul]
      rw [inv_mul_cancel₀ skN.y1.ne_zero, one_smul]
    · simp only [AsymNomineeSK.toPK, map_smul, LinearMap.smul_apply, smul_smul]
      rw [inv_mul_cancel₀ skN.y2.ne_zero, one_smul]

/-- **Exact characterization of `TkVerify`** (`main.tex:488-499`): for well-formed nominee keys,
`TkVerify` accepts `tk` iff `tk = (y₁ • σ₁, y₂ • σ₂)` AND `asymHSConvertCheck` holds. -/
theorem asymHS_tkVerify_iff {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (skN : AsymNomineeSK P d ℓ) (m : Msg)
    (σ : AsymSignature P d) (tk : AsymToken P d) :
    asymHSTkVerify hp pkS skN.toPK m σ tk = true ↔
      tk = ⟨(skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1,
            (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2⟩ ∧
      asymHSConvertCheck hp pkS m σ skN := by
  simp only [asymHSTkVerify, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have htk := (asymHS_tkVerify_token_unique skN σ tk).mp ⟨h1, h2⟩
    refine ⟨htk, ?_⟩
    subst htk
    exact h3
  · rintro ⟨rfl, hconv⟩
    have ⟨h1, h2⟩ := (asymHS_tkVerify_token_unique skN σ _).mpr rfl
    exact ⟨⟨h1, h2⟩, hconv⟩

/-- Honest `Convert` output passes `TkVerify` (`main.tex:485-499`). -/
theorem asymHS_convert_passes_tkVerify {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (skN : AsymNomineeSK P d ℓ) (m : Msg)
    (σ : AsymSignature P d) (tk : AsymToken P d)
    (hconv : asymHSConvertDet hp pkS m σ skN = some tk) :
    asymHSTkVerify hp pkS skN.toPK m σ tk = true := by
  dsimp only [asymHSConvertDet] at hconv
  split_ifs at hconv with hc
  · cases hconv
    exact (asymHS_tkVerify_iff hp pkS skN m σ _).mpr ⟨rfl, hc⟩

/-- `Confirm` relation holds for `(y₁, y₂)` iff `asymHSConvertCheck` holds (`main.tex:504`). -/
theorem asymConfirmRel_iff_convertCheck {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (skN : AsymNomineeSK P d ℓ) (m : Msg) (σ : AsymSignature P d) :
    asymConfirmRel hp pkS skN.toPK m σ (skN.y1 : ZMod (P.G₀.order d))
        (skN.y2 : ZMod (P.G₀.order d)) ↔
      asymHSConvertCheck hp pkS m σ skN := by
  have hx1 : (skN.y1 : ZMod (P.G₀.order d)) • skN.toPK.x1 = P.G₁.generator d := by
    simp only [AsymNomineeSK.toPK, smul_smul]
    rw [mul_inv_cancel₀ skN.y1.ne_zero, one_smul]
  have hx2 : (skN.y2 : ZMod (P.G₀.order d)) • skN.toPK.x2 = P.G₁.generator d := by
    simp only [AsymNomineeSK.toPK, smul_smul]
    rw [mul_inv_cancel₀ skN.y2.ne_zero, one_smul]
  simp only [asymConfirmRel, asymConfirmPairings, asymHSConvertCheck, hx1, hx2, true_and]
  set fSN := watersHash pkS.u0 pkS.u (hp.H1 skN.toPK m) +
    watersHash skN.toPK.u0' skN.toPK.u'
      (hp.groupBits (hp.H2 pkS σ.sigma1 σ.sigma2 m • P.G₁.generator d + σ.s • skN.toPK.k))
  have hlin :
      P.pair d ((skN.y1 : ZMod (P.G₀.order d)) • σ.sigma1 +
                (skN.y2 : ZMod (P.G₀.order d)) • σ.sigma2) fSN =
      (skN.y1 : ZMod (P.G₀.order d)) • P.pair d σ.sigma1 fSN +
      (skN.y2 : ZMod (P.G₀.order d)) • P.pair d σ.sigma2 fSN := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [hlin, add_assoc]

/-- `Confirm` and `Disavow` relations are exact complements for valid nominee secret keys
(`main.tex:504, 508`). -/
theorem asymConfirmRel_iff_not_disavowRel {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (pkS : AsymSignerPK P d ℓ) (skN : AsymNomineeSK P d ℓ) (m : Msg) (σ : AsymSignature P d) :
    asymConfirmRel hp pkS skN.toPK m σ (skN.y1 : ZMod (P.G₀.order d))
        (skN.y2 : ZMod (P.G₀.order d)) ↔
      ¬ asymDisavowRel hp pkS skN.toPK m σ (skN.y1 : ZMod (P.G₀.order d))
          (skN.y2 : ZMod (P.G₀.order d)) := by
  have hx1 : (skN.y1 : ZMod (P.G₀.order d)) • skN.toPK.x1 = P.G₁.generator d := by
    simp only [AsymNomineeSK.toPK, smul_smul]
    rw [mul_inv_cancel₀ skN.y1.ne_zero, one_smul]
  have hx2 : (skN.y2 : ZMod (P.G₀.order d)) • skN.toPK.x2 = P.G₁.generator d := by
    simp only [AsymNomineeSK.toPK, smul_smul]
    rw [mul_inv_cancel₀ skN.y2.ne_zero, one_smul]
  simp [asymConfirmRel, asymDisavowRel, hx1, hx2]

/-! ### Probabilistic `NominativeSignatureScheme` Instance (`main.tex:447-509`) -/

/-- Probabilistic signer key generation `KeyGen_S` (`main.tex:454-455`). -/
@[expose] noncomputable def asymHSKeyGenS (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) :
    ProbComp (AsymSignerPK P d ℓ × AsymSignerSK P d ℓ) := do
  let alphaS ← $ᵗ ZMod (P.G₀.order d)
  let hSExp ← $ᵗ ZMod (P.G₀.order d)
  let v0 ← $ᵗ ZMod (P.G₀.order d)
  let v ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
  let skS : AsymSignerSK P d ℓ :=
    ⟨alphaS, hSExp • P.G₁.generator d, v0 • P.G₁.generator d, fun i => v i • P.G₁.generator d⟩
  return (skS.toPK, skS)

/-- Probabilistic nominee key generation `KeyGen_N` (`main.tex:458-463`), sampling invertible
exponents `y₁, y₂ ∈ (ZMod p)ˣ`. -/
@[expose] noncomputable def asymHSKeyGenN (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) :
    ProbComp (AsymNomineePK P d ℓ × AsymNomineeSK P d ℓ) := do
  let alphaN ← $ᵗ ZMod (P.G₀.order d)
  let v0' ← $ᵗ ZMod (P.G₀.order d)
  let v' ← $ᵗ (Fin ℓ → ZMod (P.G₀.order d))
  let y1 ← $ᵗ (ZMod (P.G₀.order d))ˣ
  let y2 ← $ᵗ (ZMod (P.G₀.order d))ˣ
  let hNExp ← $ᵗ ZMod (P.G₀.order d)
  let kExp ← $ᵗ ZMod (P.G₀.order d)
  let skN : AsymNomineeSK P d ℓ :=
    ⟨alphaN, v0', v', y1, y2, hNExp • P.G₁.generator d, kExp • P.G₁.generator d⟩
  return (skN.toPK, skN)

/-- Complete modified asymmetric Hanaoka–Schuldt convertible nominative signature scheme
(`main.tex:447-510`) packaged as a `NominativeSignatureScheme`. -/
@[expose] noncomputable def asymHSScheme (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) :
    NominativeSignatureScheme Unit (AsymSignerPK P d ℓ) (AsymSignerSK P d ℓ)
      (AsymNomineePK P d ℓ) (AsymNomineeSK P d ℓ) Msg
      (AsymSignMsg P d) (AsymSignature P d) (AsymToken P d) where
  setup := pure ()
  keyGenS _ := asymHSKeyGenS P d ℓ
  keyGenN _ := asymHSKeyGenN P d ℓ
  sign _ pkN m skS := do
    let r ← $ᵗ ZMod (P.G₀.order d)
    return asymHSSignDet hp pkN m skS r
  receive _ pkS m δ skN := do
    if asymHSReceiveCheckBool hp pkS skN.toPK m δ then
      let r ← $ᵗ ZMod (P.G₀.order d)
      let r' ← $ᵗ ZMod (P.G₀.order d)
      let s ← $ᵗ ZMod (P.G₀.order d)
      return some (asymHSReceiveDet hp pkS m δ skN r r' s)
    else
      return none
  convert _ pkS m σ skN := pure (asymHSConvertDet hp pkS m σ skN)
  tkVerify _ pkS pkN m σ tk := asymHSTkVerify hp pkS pkN m σ tk
  confirmRel _ pkS pkN m σ skN :=
    asymConfirmRel hp pkS pkN m σ (skN.y1 : ZMod (P.G₀.order d)) (skN.y2 : ZMod (P.G₀.order d))
  disavowRel _ pkS pkN m σ skN :=
    asymDisavowRel hp pkS pkN m σ (skN.y1 : ZMod (P.G₀.order d)) (skN.y2 : ZMod (P.G₀.order d))

/-- Evaluation distribution of signer key generation `asymHSKeyGenS`. -/
theorem eval_asymHSKeyGenS (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) :
    ProbComp.eval (asymHSKeyGenS P d ℓ) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun alphaS =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun hSExp =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v0 =>
      (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun v =>
        let skS : AsymSignerSK P d ℓ :=
          ⟨alphaS, hSExp • P.G₁.generator d, v0 • P.G₁.generator d,
           fun i => v i • P.G₁.generator d⟩
        PMF.pure (skS.toPK, skS) := by
  simp only [asymHSKeyGenS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Evaluation distribution of nominee key generation `asymHSKeyGenN`. -/
theorem eval_asymHSKeyGenN (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) :
    ProbComp.eval (asymHSKeyGenN P d ℓ) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun alphaN =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun v0' =>
      (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun v' =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun y1 =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun y2 =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun hNExp =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun kExp =>
        let skN : AsymNomineeSK P d ℓ :=
          ⟨alphaN, v0', v', y1, y2, hNExp • P.G₁.generator d, kExp • P.G₁.generator d⟩
        PMF.pure (skN.toPK, skN) := by
  simp only [asymHSKeyGenN, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Evaluation distribution of `asymHSScheme`'s setup algorithm. -/
theorem eval_asymHSScheme_setup (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) :
    ProbComp.eval (asymHSScheme P d ℓ hp).setup = PMF.pure () := by
  simp only [asymHSScheme, ProbComp.eval_pure]

/-- Signer key generation of `asymHSScheme` is `asymHSKeyGenS`. -/
theorem asymHSScheme_keyGenS (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (u : Unit) :
    (asymHSScheme P d ℓ hp).keyGenS u = asymHSKeyGenS P d ℓ :=
  rfl

/-- Nominee key generation of `asymHSScheme` is `asymHSKeyGenN`. -/
theorem asymHSScheme_keyGenN (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (u : Unit) :
    (asymHSScheme P d ℓ hp).keyGenN u = asymHSKeyGenN P d ℓ :=
  rfl

/-- Evaluation distribution of `asymHSScheme`'s `Sign` algorithm. -/
theorem eval_asymHSScheme_sign (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (u : Unit)
    (pkN : AsymNomineePK P d ℓ) (m : Msg) (skS : AsymSignerSK P d ℓ) :
    ProbComp.eval ((asymHSScheme P d ℓ hp).sign u pkN m skS) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r =>
        PMF.pure (asymHSSignDet hp pkN m skS r) := by
  simp only [asymHSScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Evaluation distribution of `asymHSScheme`'s `Receive` algorithm on a passing signing message. -/
theorem eval_asymHSScheme_receive_of_check (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) (u : Unit)
    (pkS : AsymSignerPK P d ℓ) (m : Msg) (δ : AsymSignMsg P d) (skN : AsymNomineeSK P d ℓ)
    (hchk : asymHSReceiveCheck hp pkS skN.toPK m δ) :
    ProbComp.eval ((asymHSScheme P d ℓ hp).receive u pkS m δ skN) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun r' =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        PMF.pure (some (asymHSReceiveDet hp pkS m δ skN r r' s)) := by
  have hb : asymHSReceiveCheckBool hp pkS skN.toPK m δ = true :=
    (asymHSReceiveCheckBool_eq_true_iff hp pkS skN.toPK m δ).mpr hchk
  simp only [asymHSScheme, hb, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]

private theorem mem_support_asymHSKeyGenS {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    {keysS : AsymSignerPK P d ℓ × AsymSignerSK P d ℓ}
    (h : keysS ∈ (ProbComp.eval (asymHSKeyGenS P d ℓ)).support) :
    keysS.1 = keysS.2.toPK := by
  simp only [asymHSKeyGenS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

private theorem mem_support_asymHSKeyGenN {P : PairingGroupFamily} {d : P.G₀.Desc} {ℓ : ℕ}
    {keysN : AsymNomineePK P d ℓ × AsymNomineeSK P d ℓ}
    (h : keysN ∈ (ProbComp.eval (asymHSKeyGenN P d ℓ)).support) :
    keysN.1 = keysN.2.toPK := by
  simp only [asymHSKeyGenN, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

/-- **Full correctness of the modified asymmetric Hanaoka–Schuldt nominative signature scheme**
(`main.tex:447-510`): `asymHSScheme` satisfies `NominativeSignatureScheme.Correct`. -/
theorem asymHSScheme_correct (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ)
    {Msg : Type} (hp : AsymHashParams P d ℓ Msg) :
    (asymHSScheme P d ℓ hp).Correct where
  receive_some _ _ keysS hS keysN hN m δ hδ res hres := by
    have hSpk := mem_support_asymHSKeyGenS hS
    have hNpk := mem_support_asymHSKeyGenN hN
    simp only [asymHSScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hδ
    obtain ⟨r, _, rfl⟩ := hδ
    have hchk : asymHSReceiveCheckBool hp keysS.1 keysN.2.toPK m
        (asymHSSignDet hp keysN.1 m keysS.2 r) = true := by
      rw [hSpk, ← hNpk, asymHSReceiveCheckBool_eq_true_iff]
      exact asymHS_sign_passes_receive hp keysS.2 keysN.1 m r
    simp only [asymHSScheme, hchk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hres
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hres
    rfl
  convert_some _ _ keysS hS keysN hN m δ hδ σ hσ res hres := by
    have hSpk := mem_support_asymHSKeyGenS hS
    have hNpk := mem_support_asymHSKeyGenN hN
    simp only [asymHSScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hδ
    obtain ⟨r0, _, rfl⟩ := hδ
    have hchkProp : asymHSReceiveCheck hp keysS.1 keysN.2.toPK m
        (asymHSSignDet hp keysN.1 m keysS.2 r0) := by
      rw [hSpk, ← hNpk]
      exact asymHS_sign_passes_receive hp keysS.2 keysN.1 m r0
    have hchk : asymHSReceiveCheckBool hp keysS.1 keysN.2.toPK m
        (asymHSSignDet hp keysN.1 m keysS.2 r0) = true :=
      (asymHSReceiveCheckBool_eq_true_iff hp _ _ _ _).mpr hchkProp
    simp only [asymHSScheme, hchk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Option.some.injEq] at hσ
    obtain ⟨r, _, r', _, s, _, rfl⟩ := hσ
    simp only [asymHSScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    have hconv := asymHS_receive_passes_convert hp keysS.1 keysN.2 m _ hchkProp r r' s
    rw [(asymHSConvertDet_eq_some_iff hp keysS.1 m _ keysN.2).mpr hconv]
    rfl
  tkVerify_true _ _ keysS hS keysN hN m _ _ σ _ tk htk := by
    have hNpk := mem_support_asymHSKeyGenN hN
    simp only [asymHSScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at htk
    rw [hNpk]
    exact asymHS_convert_passes_tkVerify hp keysS.1 keysN.2 m σ tk htk.symm
  confirm_holds _ _ keysS hS keysN hN m δ hδ σ hσ := by
    have hSpk := mem_support_asymHSKeyGenS hS
    have hNpk := mem_support_asymHSKeyGenN hN
    simp only [asymHSScheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hδ
    obtain ⟨r0, _, rfl⟩ := hδ
    have hchkProp : asymHSReceiveCheck hp keysS.1 keysN.2.toPK m
        (asymHSSignDet hp keysN.1 m keysS.2 r0) := by
      rw [hSpk, ← hNpk]
      exact asymHS_sign_passes_receive hp keysS.2 keysN.1 m r0
    have hchk : asymHSReceiveCheckBool hp keysS.1 keysN.2.toPK m
        (asymHSSignDet hp keysN.1 m keysS.2 r0) = true :=
      (asymHSReceiveCheckBool_eq_true_iff hp _ _ _ _).mpr hchkProp
    simp only [asymHSScheme, hchk, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      Option.some.injEq] at hσ
    obtain ⟨r, _, r', _, s, _, rfl⟩ := hσ
    change asymConfirmRel hp keysS.1 keysN.1 m _ _ _
    rw [hNpk, asymConfirmRel_iff_convertCheck, ← hNpk]
    exact asymHS_receive_passes_convert hp keysS.1 keysN.2 m _ hchkProp r r' s
  confirm_disavow_disjoint _ _ keysS _ keysN _ m σ hboth :=
    hboth.2.2.2 hboth.1.2.2

/-! ### Interactive `Confirm` and `Disavow` Sigma Protocols (`main.tex:502-509`) -/

/-- Statement type `(pk_S, pk_N, m, σ)` for the interactive `Confirm` / `Disavow` protocols. -/
abbrev AsymProtocolStmt (P : PairingGroupFamily) (d : P.G₀.Desc) (ℓ : ℕ) (Msg : Type) :=
  AsymSignerPK P d ℓ × AsymNomineePK P d ℓ × Msg × AsymSignature P d

/-- Linear map `ψ(y₁, y₂) = (y₁ • x₁, y₂ • x₂, y₁ • e₃ + y₂ • e₄)` for the `Confirm` ZKPK
(`main.tex:504`). -/
@[expose] def asymConfirmLinearMap {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (stmt : AsymProtocolStmt P d ℓ Msg) :
    (ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) →ₗ[ZMod (P.G₀.order d)]
      (P.G₁.Carrier d × P.G₁.Carrier d × P.GT.Carrier d) :=
  let (_, pkN, m, σ) := stmt
  let (_, _, e3, e4) := asymConfirmPairings hp stmt.1 pkN m σ
  { toFun := fun w => (w.1 • pkN.x1, w.2 • pkN.x2, w.1 • e3 + w.2 • e4)
    map_add' := fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, add_smul, Prod.mk_add_mk]
      congr 1; congr 1; abel
    map_smul' := fun c a => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add,
        RingHom.id_apply, Prod.smul_mk] }

/-- Target `(g₂, g₂, e₁ - e₂)` for the `Confirm` ZKPK (`main.tex:504`). -/
@[expose] def asymConfirmTarget {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (stmt : AsymProtocolStmt P d ℓ Msg) :
    P.G₁.Carrier d × P.G₁.Carrier d × P.GT.Carrier d :=
  let (e1, e2, _, _) := asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2
  (P.G₁.generator d, P.G₁.generator d, e1 - e2)

/-- The `Confirm` linear equation `ψ(y₁, y₂) = target` is equivalent to `asymConfirmRel`
(`main.tex:504`). -/
theorem asymConfirmLinear_eq_iff {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (stmt : AsymProtocolStmt P d ℓ Msg) (w : ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) :
    asymConfirmLinearMap hp stmt w = asymConfirmTarget hp stmt ↔
      asymConfirmRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 w.1 w.2 := by
  simp only [asymConfirmLinearMap, asymConfirmTarget, asymConfirmRel, LinearMap.coe_mk,
    AddHom.coe_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have h4 : (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).1 -
        (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).2.1 =
        w.1 • (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).2.2.1 +
        w.2 • (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).2.2.2 := h3.symm
    have h5 := eq_add_of_sub_eq h4
    rw [add_comm] at h5
    simpa [add_assoc] using h5
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [h3, add_assoc, add_sub_cancel_left]

/-- Interactive Sigma protocol for `Confirm` (`main.tex:502-504`), instantiated via
`Cslib.Crypto.Protocols.SigmaProtocol.linear`. -/
@[expose] noncomputable def asymConfirmSigma {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    SigmaProtocol (ZMod (P.G₀.order d) × ZMod (P.G₀.order d))
      (AsymProtocolStmt P d ℓ Msg)
      (P.G₁.Carrier d × P.G₁.Carrier d × P.GT.Carrier d)
      C
      (ZMod (P.G₀.order d) × ZMod (P.G₀.order d)) :=
  SigmaProtocol.linear (asymConfirmLinearMap hp) (asymConfirmTarget hp) ι

/-- Completeness of `asymConfirmSigma` for `asymConfirmRel` (`main.tex:502-504`). -/
theorem asymConfirmSigma_complete {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    (asymConfirmSigma hp ι).Complete
      (fun w stmt => asymConfirmRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 w.1 w.2) :=
  (SigmaProtocol.linear_complete (asymConfirmLinearMap hp) (asymConfirmTarget hp) ι).mono
    fun w stmt h => (asymConfirmLinear_eq_iff hp stmt w).mpr h

/-- Special soundness of `asymConfirmSigma` for `asymConfirmRel` (`main.tex:502-504`). -/
theorem asymConfirmSigma_specialSoundness {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    (asymConfirmSigma hp ι).SpecialSoundness
      (fun w stmt => asymConfirmRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 w.1 w.2)
      (SigmaProtocol.linearExtract ι) :=
  (SigmaProtocol.linear_specialSoundness (asymConfirmLinearMap hp) (asymConfirmTarget hp) ι).mono
    fun w stmt h => (asymConfirmLinear_eq_iff hp stmt w).mp h

/-- Special honest-verifier zero knowledge (non-transferability) of `asymConfirmSigma`
(`main.tex:269, 502-504`). -/
theorem asymConfirmSigma_specialHVZK {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    (asymConfirmSigma hp ι).SpecialHVZK
      (fun w stmt => asymConfirmRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 w.1 w.2)
      (SigmaProtocol.linearSimulate (asymConfirmLinearMap hp) (asymConfirmTarget hp) ι) :=
  (SigmaProtocol.linear_specialHVZK (asymConfirmLinearMap hp) (asymConfirmTarget hp) ι).mono
    fun w stmt h => (asymConfirmLinear_eq_iff hp stmt w).mpr h

/-- Extended witness type `((y₁, y₂), c, (z₁, z₂))` for the linear `Disavow` Sigma protocol
(`main.tex:506-508`), where `c` is the inverse discrete logarithm of `e₁ - e₂ - y₁ • e₃ - y₂ • e₄`
and `(z₁, z₂) = (c * y₁, c * y₂)`. -/
abbrev AsymDisavowWitness (q : ℕ) :=
  (ZMod q × ZMod q) × ZMod q × (ZMod q × ZMod q)

/-- Codomain `G₂⁴ × G_T` for the linear `Disavow` Sigma protocol. -/
abbrev AsymDisavowTarget (P : PairingGroupFamily) (d : P.G₀.Desc) :=
  P.G₁.Carrier d × P.G₁.Carrier d × P.G₁.Carrier d × P.G₁.Carrier d × P.GT.Carrier d

/-- Linear map encoding the `Disavow` relation `y₁ • x₁ = g₂ ∧ y₂ • x₂ = g₂ ∧ e₁ ≠ e₂ + y₁ • e₃ +
y₂ • e₄` via `z₁ • x₁ - c • g₂ = 0`, `z₂ • x₂ - c • g₂ = 0`, and
`c • (e₁ - e₂) - z₁ • e₃ - z₂ • e₄ = g_T`. -/
@[expose] def asymDisavowLinearMap {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (stmt : AsymProtocolStmt P d ℓ Msg) :
    AsymDisavowWitness (P.G₀.order d) →ₗ[ZMod (P.G₀.order d)] AsymDisavowTarget P d :=
  let (pkS, pkN, m, σ) := stmt
  let (e1, e2, e3, e4) := asymConfirmPairings hp pkS pkN m σ
  let g2 := P.G₁.generator d
  { toFun := fun w =>
      (w.1.1 • pkN.x1,
       w.1.2 • pkN.x2,
       w.2.2.1 • pkN.x1 - w.2.1 • g2,
       w.2.2.2 • pkN.x2 - w.2.1 • g2,
       w.2.1 • (e1 - e2) - w.2.2.1 • e3 - w.2.2.2 • e4)
    map_add' := fun a b => by
      simp only [Prod.fst_add, Prod.snd_add, add_smul, Prod.mk_add_mk]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> abel_nf
    map_smul' := fun r a => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_sub,
        RingHom.id_apply, Prod.smul_mk] }

/-- Target `(g₂, g₂, 0, 0, g_T)` for the linear `Disavow` Sigma protocol. -/
@[expose] def asymDisavowTarget (P : PairingGroupFamily) (d : P.G₀.Desc) :
    AsymDisavowTarget P d :=
  (P.G₁.generator d, P.G₁.generator d, 0, 0, P.GT.generator d)

/-- Exact equivalence between the 5-equation linear `Disavow` system and `asymDisavowRel`
(`main.tex:508`): a scalar triple `(c, z₁, z₂)` satisfies `asymDisavowLinearMap` at
`((y₁, y₂), c, (z₁, z₂))` iff `(y₁, y₂)` satisfies `asymDisavowRel`. -/
theorem asymDisavow_linear_exists_iff {Msg : Type} (hp : AsymHashParams P d ℓ Msg)
    (stmt : AsymProtocolStmt P d ℓ Msg) (y1 y2 : ZMod (P.G₀.order d)) :
    (∃ c z1 z2 : ZMod (P.G₀.order d),
      asymDisavowLinearMap hp stmt ((y1, y2), c, (z1, z2)) = asymDisavowTarget P d) ↔
    asymDisavowRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 y1 y2 := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  set e1 := (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).1
  set e2 := (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).2.1
  set e3 := (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).2.2.1
  set e4 := (asymConfirmPairings hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2).2.2.2
  constructor
  · rintro ⟨c, z1, z2, heq⟩
    simp only [asymDisavowLinearMap, asymDisavowTarget, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq] at heq
    rcases heq with ⟨hx1, hx2, hz1, hz2, hgt⟩
    refine ⟨hx1, hx2, fun hbad => ?_⟩
    change e1 = e2 + y1 • e3 + y2 • e4 at hbad
    have hx1_ne : stmt.2.1.x1 ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hx1
      exact P.G₁.generator_ne_zero d hx1.symm
    have hx2_ne : stmt.2.1.x2 ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hx2
      exact P.G₁.generator_ne_zero d hx2.symm
    have hz1_eq : z1 = c * y1 := by
      have hsub : (z1 - c * y1) • stmt.2.1.x1 = 0 := by
        rw [sub_smul, mul_smul, hx1]
        exact hz1
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx1_ne)
    have hz2_eq : z2 = c * y2 := by
      have hsub : (z2 - c * y2) • stmt.2.1.x2 = 0 := by
        rw [sub_smul, mul_smul, hx2]
        exact hz2
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hx2_ne)
    have hzero : c • (e1 - e2) - z1 • e3 - z2 • e4 = 0 := by
      rw [hz1_eq, hz2_eq, mul_smul, mul_smul, hbad]
      have hsub : e2 + y1 • e3 + y2 • e4 - e2 = y1 • e3 + y2 • e4 := by abel
      rw [hsub, smul_add]
      abel
    rw [hzero] at hgt
    exact P.GT.generator_ne_zero d hgt.symm
  · rintro ⟨hx1, hx2, hne⟩
    have hd_ne : e1 - e2 - y1 • e3 - y2 • e4 ≠ 0 := by
      intro h0
      apply hne
      change e1 = e2 + y1 • e3 + y2 • e4
      calc e1 = (e1 - e2 - y1 • e3 - y2 • e4) + (e2 + y1 • e3 + y2 • e4) := by abel
        _ = 0 + (e2 + y1 • e3 + y2 • e4) := by rw [h0]
        _ = e2 + y1 • e3 + y2 • e4 := zero_add _
    have hsurjT : Function.Surjective (fun α : ZMod (P.G₀.order d) => α • P.GT.generator d) :=
      P.GT.toFamily.smul_generator_surjective d
    obtain ⟨α, hα⟩ := hsurjT (e1 - e2 - y1 • e3 - y2 • e4)
    dsimp only at hα
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hα
      exact hd_ne hα.symm
    refine ⟨α⁻¹, α⁻¹ * y1, α⁻¹ * y2, ?_⟩
    simp only [asymDisavowLinearMap, asymDisavowTarget, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.mk.injEq]
    refine ⟨hx1, hx2, ?_, ?_, ?_⟩
    · rw [mul_smul, hx1, sub_self]
    · rw [mul_smul, hx2, sub_self]
    · calc α⁻¹ • (e1 - e2) - (α⁻¹ * y1) • e3 - (α⁻¹ * y2) • e4
          = α⁻¹ • (e1 - e2 - y1 • e3 - y2 • e4) := by
            simp only [mul_smul, smul_sub]
        _ = α⁻¹ • (α • P.GT.generator d) := by rw [← hα]
        _ = P.GT.generator d := by rw [smul_smul, inv_mul_cancel₀ hα_ne, one_smul]

/-- Interactive Sigma protocol for `Disavow` (`main.tex:506-508`), instantiated via
`Cslib.Crypto.Protocols.SigmaProtocol.linear`. -/
@[expose] noncomputable def asymDisavowSigma {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    SigmaProtocol (AsymDisavowWitness (P.G₀.order d))
      (AsymProtocolStmt P d ℓ Msg)
      (AsymDisavowTarget P d)
      C
      (AsymDisavowWitness (P.G₀.order d)) :=
  SigmaProtocol.linear (asymDisavowLinearMap hp) (fun _ => asymDisavowTarget P d) ι

/-- Completeness of `asymDisavowSigma` (`main.tex:506-508`). -/
theorem asymDisavowSigma_complete {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    (asymDisavowSigma hp ι).Complete
      (fun w stmt => asymDisavowLinearMap hp stmt w = asymDisavowTarget P d) :=
  SigmaProtocol.linear_complete (asymDisavowLinearMap hp) (fun _ => asymDisavowTarget P d) ι

/-- Special soundness of `asymDisavowSigma`, extracting a witness satisfying `asymDisavowRel`
(`main.tex:506-508`). -/
theorem asymDisavowSigma_specialSoundness {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    (asymDisavowSigma hp ι).SpecialSoundness
      (fun w stmt => asymDisavowRel hp stmt.1 stmt.2.1 stmt.2.2.1 stmt.2.2.2 w.1.1 w.1.2)
      (SigmaProtocol.linearExtract ι) :=
  (SigmaProtocol.linear_specialSoundness (asymDisavowLinearMap hp)
    (fun _ => asymDisavowTarget P d) ι).mono fun w stmt h =>
      (asymDisavow_linear_exists_iff hp stmt w.1.1 w.1.2).mp ⟨w.2.1, w.2.2.1, w.2.2.2, h⟩

/-- Special honest-verifier zero knowledge (non-transferability) of `asymDisavowSigma`
(`main.tex:269, 506-508`). -/
theorem asymDisavowSigma_specialHVZK {Msg C : Type} (hp : AsymHashParams P d ℓ Msg)
    (ι : C ↪ ZMod (P.G₀.order d)) :
    (asymDisavowSigma hp ι).SpecialHVZK
      (fun w stmt => asymDisavowLinearMap hp stmt w = asymDisavowTarget P d)
      (SigmaProtocol.linearSimulate (asymDisavowLinearMap hp)
        (fun _ => asymDisavowTarget P d) ι) :=
  SigmaProtocol.linear_specialHVZK (asymDisavowLinearMap hp) (fun _ => asymDisavowTarget P d) ι

end AsymmetricHS

/-! ### Formalization Notes Counterexamples (`main.tex:387, 429, 434, 472, 474`) -/

/-- Literal printed Waters product exponent `v₀' + ∏_{i=1}^ℓ v'_i M_{N,i}` from
`main.tex:387, 429, 434, 474, 525, 526` (where `M_{N,i} ∈ {0, 1}`). -/
@[expose] def literalProductExp {q ℓ : ℕ}
    (v0' : ZMod q) (v' : Fin ℓ → ZMod q) (m : Fin ℓ → Bool) : ZMod q :=
  v0' + ∏ i : Fin ℓ, if m i then v' i else 0

/-- **Counterexample to the literal printed product exponent** (`main.tex:387, 429, 434, 474`):
over the prime-order bilinear pairing `(a, b) ↦ a * b` on `ZMod 5` with `ℓ = 2`, `v' = (1, 1)`,
and `mN = (true, false)`, replacing `watersExp` (`∑`) with `literalProductExp` (`∏`) yields
`σ₃` that fails the `Convert` / `TkVerify` pairing equation on an honest signature. -/
theorem counterexample_product_exponent_fails :
    ∃ (v0' : ZMod 5) (v' : Fin 2 → ZMod 5) (mN : Fin 2 → Bool),
      literalProductExp v0' v' mN ≠ watersExp v0' v' mN ∧
      ∀ (δ1' : ZMod 5), δ1' ≠ 0 →
        literalProductExp v0' v' mN * δ1' ≠ watersExp v0' v' mN * δ1' := by
  refine ⟨0, fun _ => 1, fun i => decide (i = 0), ?_, ?_⟩
  · decide
  · intro δ1' hne hEq
    have h1 : literalProductExp (0 : ZMod 5) (fun _ : Fin 2 => (1 : ZMod 5))
        (fun i : Fin 2 => decide (i = 0)) = 0 := by
      decide
    have h2 : watersExp (0 : ZMod 5) (fun _ : Fin 2 => (1 : ZMod 5))
        (fun i : Fin 2 => decide (i = 0)) = 1 := by
      decide
    rw [h1, h2, zero_mul, one_mul] at hEq
    exact hne hEq.symm

/-- **Counterexample to the literal `δ₂` typo in asymmetric `Receive`** (`main.tex:472`):
checking `e(g_S, h_S) + e(δ₁, F_S(M_S)) = e(g₁, δ₂)` (instead of `e(g₁, δ₃)` as in
`main.tex:436`) rejects an honest `Sign` output `(r • g₁, r • g₂, α_S • h_S + r • F_S(M_S))`
over any prime-order pairing group whenever `α_S = 1, h_S = g₂, F_S(M_S) = 0, r = 0`. -/
theorem counterexample_receive_delta2_typo_fails (P : PairingGroupFamily) (d : P.G₀.Desc) :
    let g1 := P.G₀.generator d
    let g2 := P.G₁.generator d
    let gS := (1 : ZMod (P.G₀.order d)) • g1
    let hS := g2
    let fS : P.G₁.Carrier d := 0
    let δ1 : P.G₀.Carrier d := (0 : ZMod (P.G₀.order d)) • g1
    let δ2 : P.G₁.Carrier d := (0 : ZMod (P.G₀.order d)) • g2
    let δ3 : P.G₁.Carrier d := (1 : ZMod (P.G₀.order d)) • hS + (0 : ZMod (P.G₀.order d)) • fS
    P.pair d gS hS + P.pair d δ1 fS = P.pair d g1 δ3 ∧
    P.pair d gS hS + P.pair d δ1 fS ≠ P.pair d g1 δ2 := by
  refine ⟨?_, ?_⟩
  · simp [one_smul, zero_smul, map_zero]
  · simp only [one_smul, zero_smul, map_zero, add_zero, P.pair_generator]
    exact P.GT.generator_ne_zero d

/-- **Counterexample to the `pk_N` vs `pk_S` hash input mismatch** (`main.tex:387, 391, 474, 478`):
if `Receive` computes `t_R = H₂(pk_N, ...)` while `Convert`/`TkVerify` computes
`t_V = H₂(pk_S, ...)` with distinct resulting bitstrings `mN_R ≠ mN_V` (e.g., `(true, false)`
vs `(false, false)`), the verification equation fails for any nonzero `δ₁'`. -/
theorem counterexample_h2_pkN_pkS_mismatch_fails :
    ∃ (v0' : ZMod 5) (v' : Fin 2 → ZMod 5) (mN_R mN_V : Fin 2 → Bool),
      mN_R ≠ mN_V ∧
      ∀ (δ1' : ZMod 5), δ1' ≠ 0 →
        watersExp v0' v' mN_R * δ1' ≠ watersExp v0' v' mN_V * δ1' := by
  refine ⟨0, fun _ => 1, fun i => decide (i = 0), fun _ => false, ?_, ?_⟩
  · decide
  · intro δ1' hne hEq
    have h1 : watersExp (0 : ZMod 5) (fun _ : Fin 2 => (1 : ZMod 5))
        (fun i : Fin 2 => decide (i = 0)) = 1 := by decide
    have h2 : watersExp (0 : ZMod 5) (fun _ : Fin 2 => (1 : ZMod 5))
        (fun _ : Fin 2 => false) = 0 := by decide
    rw [h1, h2, one_mul, zero_mul] at hEq
    exact hne hEq

end Papers.arxiv_2506_17504
