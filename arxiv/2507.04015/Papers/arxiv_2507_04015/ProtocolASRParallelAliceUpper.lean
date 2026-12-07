module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2507_04015.ProtocolASRParallel
import Papers.arxiv_2507_04015.ProtocolASRAliceUpper

/-!
# Cheating Alice Upper Bound for Parallel Protocol 4 (Theorem C.1, Part 1)

Establishes the cheating Alice probability definitions and upper bound `P_A^* ≤ (2 + √2)/4`
for the literal `N - ⌊√N⌋`-instance parallel formulation `protocolASRParallel N` of Protocol 4
(`main.tex:458-504, 795-814`), valid for **every** `N : ℕ` and **every** ROT instance
`r : UntestedIdx N`.

## Main definitions

* `asrParallelAliceSuccessProb`: dishonest Alice success probability at instance `r`.
* `asrParallelAliceCheatingProb`: optimal cheating probability `P_A^*` at instance `r`.
* `asrParallelGammaA`: Alice cheating advantage `γ_A = P_A^* / (3/4)`.

## Main results

* `protocolASRParallel_aliceCheatingProb_le`: `asrParallelAliceCheatingProb N r ≤ (2 + √2)/4`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Cheating Alice in Parallel Protocol 4 (Theorem C.1) -/

/-- Dishonest Alice's success probability of learning Bob's data bit `y r` at ROT instance
`r : UntestedIdx N` under cheating strategy `S` in parallel Protocol 4. -/
noncomputable def asrParallelAliceSuccessProb (N : ℕ) (r : UntestedIdx N)
    (S : CheatingAlice (protocolASRParallel N) Bool) : ℝ :=
  ∑ y : UntestedIdx N → Bool, (protocolASRParallel N).aliceCheatProb S (y r) y

theorem asrParallelAliceSuccessProb_eq (N : ℕ) (r : UntestedIdx N)
    (S : CheatingAlice (protocolASRParallel N) Bool) :
    asrParallelAliceSuccessProb N r S =
      ∑ y : UntestedIdx N → Bool, (protocolASRParallel N).aliceCheatProb S (y r) y := by rfl

theorem asrParallelAliceSuccessProb_nonneg (N : ℕ) (r : UntestedIdx N)
    (S : CheatingAlice (protocolASRParallel N) Bool) :
    0 ≤ asrParallelAliceSuccessProb N r S :=
  Finset.sum_nonneg fun y _ => (protocolASRParallel N).aliceCheatProb_nonneg S (y r) y

theorem asrParallelAliceSuccessProb_le_one (N : ℕ) (r : UntestedIdx N)
    (S : CheatingAlice (protocolASRParallel N) Bool) :
    asrParallelAliceSuccessProb N r S ≤ 1 := by
  calc asrParallelAliceSuccessProb N r S
      ≤ ∑ y : UntestedIdx N → Bool, ∑ g : Bool, (protocolASRParallel N).aliceCheatProb S g y := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact Finset.single_le_sum (fun g _ => (protocolASRParallel N).aliceCheatProb_nonneg S g y)
          (Finset.mem_univ (y r))
    _ = ∑ g : Bool, ∑ y : UntestedIdx N → Bool, (protocolASRParallel N).aliceCheatProb S g y :=
        Finset.sum_comm
    _ = 1 := (protocolASRParallel N).sum_aliceCheatProb S

/-- Optimal cheating probability `P_A^*` of dishonest Alice on ROT instance `r` of parallel
Protocol 4. -/
noncomputable def asrParallelAliceCheatingProb (N : ℕ) (r : UntestedIdx N) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingAlice (protocolASRParallel N) Bool,
    p = asrParallelAliceSuccessProb N r S }

/-- Alice's cheating advantage `γ_A = P_A^* / (3/4)` on instance `r` of parallel Protocol 4. -/
noncomputable def asrParallelGammaA (N : ℕ) (r : UntestedIdx N) : ℝ :=
  asrParallelAliceCheatingProb N r / (3 / 4)

theorem asrParallelAliceCheatingProb_bddAbove (N : ℕ) (r : UntestedIdx N) :
    BddAbove { p : ℝ | ∃ S : CheatingAlice (protocolASRParallel N) Bool,
      p = asrParallelAliceSuccessProb N r S } :=
  ⟨1, by rintro p ⟨S, rfl⟩; exact asrParallelAliceSuccessProb_le_one N r S⟩

theorem asrParallelAliceSuccessProb_le_cheatingProb (N : ℕ) (r : UntestedIdx N)
    (S : CheatingAlice (protocolASRParallel N) Bool) :
    asrParallelAliceSuccessProb N r S ≤ asrParallelAliceCheatingProb N r :=
  le_csSup (asrParallelAliceCheatingProb_bddAbove N r) ⟨S, rfl⟩

theorem asrParallelAliceCheatingProb_le {N : ℕ} {r : UntestedIdx N} {c : ℝ}
    (h : ∀ S : CheatingAlice (protocolASRParallel N) Bool,
      asrParallelAliceSuccessProb N r S ≤ c) :
    asrParallelAliceCheatingProb N r ≤ c := by
  refine csSup_le ?_ ?_
  · refine ⟨asrParallelAliceSuccessProb N r
      (CheatingAlice.honestWithPOVM (protocolASRParallel N)
        ((protocolASRParallel N).measA.map fun _ => false)), ?_⟩
    exact ⟨_, rfl⟩
  · rintro p ⟨S, rfl⟩; exact h S

private def asrParallelShiftEquiv {N : ℕ} (A' : Type) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) :
    (A' × ASRMsgParallel N) ≃ (A' × ASRMsgParallel N) where
  toFun am := (am.1, (am.2.1, am.2.2.1, (xorTestAnn am.2.2.2.1 xS, xorUntested am.2.2.2.2 pRest)))
  invFun am := (am.1, (am.2.1, am.2.2.1, (xorTestAnn am.2.2.2.1 xS, xorUntested am.2.2.2.2 pRest)))
  left_inv := fun ⟨_, _, _, _, _⟩ => by simp [xorTestAnn_self_cancel, xorUntested_self_cancel]
  right_inv := fun ⟨_, _, _, _, _⟩ => by simp [xorTestAnn_self_cancel, xorUntested_self_cancel]

private theorem star_mulVec_dotProduct_mulVec_par {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) (v : κ → ℂ) :
    star (M *ᵥ v) ⬝ᵥ (A *ᵥ (M *ᵥ v)) = star v ⬝ᵥ ((Mᴴ * A * M) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

private theorem protocolASRParallel_alice_per_qS {N : ℕ} {A' : Type} [Fintype A']
    (φ : EuclideanSpace ℂ (A' × (TestSubset N × (TestAnn N × (UntestedIdx N → Bool)))))
    (S_sub : TestSubset N) (r₀ : UntestedIdx N)
    (G : TestAnn N → (UntestedIdx N → Bool) → Bool →
      Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ)
    (F : Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ)
    (hG_psd : ∀ xS pRest g, (G xS pRest g).PosSemidef)
    (hG_sum : ∀ xS pRest, G xS pRest false + G xS pRest true = F) :
    let st : (Fin N → Bool × Bool) → EuclideanSpace ℂ (A' × ASRMsgParallel N) :=
      fun x => WithLp.toLp 2 fun am =>
        φ.ofLp (am.1, am.2.2) * (prodKet (fun i => asrPsi (x i))).ofLp am.2.1
    (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
      (star (st x).ofLp ⬝ᵥ
        (G (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
          (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
          (st x).ofLp)).re) ≤
    ((2 + Real.sqrt 2) / 4) *
      ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
        (star (st x).ofLp ⬝ᵥ (F *ᵥ (st x).ofLp)).re := by
  intro st
  let j : Fin N := untestedIndex S_sub r₀
  let eX := splitFinFun (α := Bool × Bool) j
  let eP := splitFinFun (α := Bool) j
  rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
  have hinnerP : ∀ (xRest : { i : Fin N // i ≠ j } → Bool × Bool),
      (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
        (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
          (G (fun k => eX.symm (xRest, c) (testedIndex S_sub k))
            (fun r => p (untestedIndex S_sub r))
            (selectBit (eX.symm (xRest, c) j) (p j)) *ᵥ
            (st (eX.symm (xRest, c))).ofLp)).re) ≤
      ((2 + Real.sqrt 2) / 4) *
        ∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
          (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
            (F *ᵥ (st (eX.symm (xRest, c))).ofLp)).re := by
    intro xRest
    let xS : TestAnn N :=
      fun k => xRest ⟨testedIndex S_sub k, testedIndex_ne_untestedIndex S_sub k r₀⟩
    have hxS_eq : ∀ c : Bool × Bool,
        (fun k => eX.symm (xRest, c) (testedIndex S_sub k)) = xS := by
      intro c; funext k
      simp only [eX, splitFinFun_symm_apply, xS]
      split_ifs with h
      · exact absurd h (testedIndex_ne_untestedIndex S_sub k r₀)
      · rfl
    have hxJ_eq : ∀ c : Bool × Bool, eX.symm (xRest, c) j = c := fun c => by
      simp [eX, splitFinFun_symm_apply]
    let restProd : QReg N → ℂ := fun q =>
      ∏ i : { i : Fin N // i ≠ j }, (asrPsi (xRest i)).ofLp (q i.1)
    let V' : Matrix (A' × ASRMsgParallel N) QubitPair ℂ :=
      Matrix.of fun am u => if am.2.1 j = u then φ.ofLp (am.1, am.2.2) * restProd am.2.1 else 0
    have hV'_mul : ∀ c : Bool × Bool,
        V' *ᵥ (asrPsi c).ofLp = (st (eX.symm (xRest, c))).ofLp := by
      intro c; funext ⟨a', q, m2⟩
      simp only [mulVec, dotProduct, V', Matrix.of_apply, st, prodKet_apply]
      rw [Finset.sum_eq_single (q j)]
      · simp only [ite_true]
        have hprod_split : (∏ i : Fin N, (asrPsi (eX.symm (xRest, c) i)).ofLp (q i)) =
            restProd q * (asrPsi c).ofLp (q j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hxJ_eq c, mul_comm]
          congr 1
          let emb : { i : Fin N // i ≠ j } ≃ { i : Fin N // i ∈ Finset.univ.erase j } :=
            { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
              invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_erase.mp hi).1⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          rw [← Finset.prod_attach (Finset.univ.erase j)]
          dsimp only [restProd]
          rw [← Equiv.prod_comp emb.symm]
          refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [emb, eX, splitFinFun_symm_apply, hne]
        rw [hprod_split]; ring
      · intro u _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hquad : ∀ (X : Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ) (c : Bool × Bool),
        star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ (X *ᵥ (st (eX.symm (xRest, c))).ofLp) =
        star (asrPsi c).ofLp ⬝ᵥ ((V'ᴴ * X * V') *ᵥ (asrPsi c).ofLp) := fun X c => by
      rw [← hV'_mul c]
      exact star_mulVec_dotProduct_mulVec_par V' X (asrPsi c).ofLp
    let pRestOf (pRest : { i : Fin N // i ≠ j } → Bool) (pj : Bool) : UntestedIdx N → Bool :=
      fun r => (eP.symm (pRest, pj)) (untestedIndex S_sub r)
    let M (pRest : { i : Fin N // i ≠ j } → Bool) :
        Bool → Bool → Matrix QubitPair QubitPair ℂ := fun pj g =>
      V'ᴴ * G xS (pRestOf pRest pj) g * V'
    let H : Matrix QubitPair QubitPair ℂ := V'ᴴ * F * V'
    have hM_psd : ∀ pRest pj g, (M pRest pj g).PosSemidef := fun pRest pj g =>
      (hG_psd xS (pRestOf pRest pj) g).conjTranspose_mul_mul_same V'
    have hM_sum : ∀ pRest pj, M pRest pj false + M pRest pj true = H := by
      intro pRest pj; dsimp only [M, H]
      rw [← Matrix.add_mul, ← Matrix.mul_add, hG_sum xS (pRestOf pRest pj)]
    have hlhs : (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
          (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
            (G (fun k => eX.symm (xRest, c) (testedIndex S_sub k))
              (fun r => p (untestedIndex S_sub r))
              (selectBit (eX.symm (xRest, c) j) (p j)) *ᵥ
              (st (eX.symm (xRest, c))).ofLp)).re) =
        ∑ pRest : { i : Fin N // i ≠ j } → Bool, ∑ pj : Bool, ∑ c : Bool × Bool,
          (star (asrPsi c).ofLp ⬝ᵥ (M pRest pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re := by
      simp_rw [hxS_eq, hxJ_eq]
      have h1 : ∀ c : Bool × Bool,
          (∑ p : Fin N → Bool,
            (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
              (G xS (fun r => p (untestedIndex S_sub r)) (selectBit c (p j)) *ᵥ
                (st (eX.symm (xRest, c))).ofLp)).re) =
          ∑ pRest : { i : Fin N // i ≠ j } → Bool, ∑ pj : Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (M pRest pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re := by
        intro c
        rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pRest _ => Finset.sum_congr rfl fun pj _ => ?_
        have hpj : eP.symm (pRest, pj) j = pj := by simp [eP, splitFinFun_symm_apply]
        rw [hpj, hquad]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pRest _ => Finset.sum_comm
    have hrhs : (∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
          (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
            (F *ᵥ (st (eX.symm (xRest, c))).ofLp)).re) =
        ∑ _pRest : { i : Fin N // i ≠ j } → Bool,
          2 * ∑ c : Bool × Bool, (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re := by
      simp_rw [hquad]
      change (∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
        (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re) = _
      have h1 : ∀ c : Bool × Bool,
          (∑ _p : Fin N → Bool, (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re) =
          ∑ _pRest : { i : Fin N // i ≠ j } → Bool,
            2 * (star (asrPsi c).ofLp ⬝ᵥ (H *ᵥ (asrPsi c).ofLp)).re := by
        intro c
        rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pRest _ => ?_
        simp [two_mul]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pRest _ => (Finset.mul_sum _ _ _).symm
    rw [hlhs, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun pRest _ => ?_
    have hbd := single_copy_alice_dual_bound (M pRest) H (hM_psd pRest) (hM_sum pRest)
    linarith
  calc _ ≤ ∑ xRest : { i : Fin N // i ≠ j } → Bool × Bool,
          ((2 + Real.sqrt 2) / 4) *
            ∑ c : Bool × Bool, ∑ _p : Fin N → Bool,
              (star (st (eX.symm (xRest, c))).ofLp ⬝ᵥ
                (F *ᵥ (st (eX.symm (xRest, c))).ofLp)).re :=
        Finset.sum_le_sum fun xRest _ => hinnerP xRest
    _ = ((2 + Real.sqrt 2) / 4) *
          ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
            (star (st x).ofLp ⬝ᵥ (F *ᵥ (st x).ofLp)).re := by
        rw [← Finset.mul_sum]
        congr 1
        rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]

private theorem trace_kronecker_liftA_conj_par {A' M B : Type} [Fintype A'] [Fintype M] [Fintype B]
    [DecidableEq M] [DecidableEq B]
    (U : Matrix (A' × M) (A' × M) ℂ) (EA : Matrix A' A' ℂ) (EB : Matrix B B ℂ)
    (ψ : EuclideanSpace ℂ (A' × (M × B))) :
    ((EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) *
      (liftA U * pureState ψ * (liftA U)ᴴ)).trace =
    (((Uᴴ * (EA ⊗ₖ (1 : Matrix M M ℂ)) * U) ⊗ₖ EB) *
      (pureState ψ).submatrix
        (fun p : (A' × M) × B => (p.1.1, p.1.2, p.2))
        (fun p : (A' × M) × B => (p.1.1, p.1.2, p.2))).trace := by
  let assoc : ((A' × M) × B) ≃ (A' × (M × B)) := Equiv.prodAssoc A' M B
  have hU : (liftA (B := B) U)ᴴ * (EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) * liftA U =
      ((Uᴴ * (EA ⊗ₖ (1 : Matrix M M ℂ)) * U) ⊗ₖ EB).submatrix assoc.symm assoc.symm := by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, liftA_apply, kroneckerMap_apply,
      Matrix.one_apply, submatrix_apply, assoc, Equiv.prodAssoc_symm_apply]
    have hL : ∀ z : A' × (M × B),
        (∑ w : A' × (M × B),
          star (if w.2.2 = b₁ then U (w.1, w.2.1) (a₁, m₁) else 0) *
          (EA w.1 z.1 * ((if w.2.1 = z.2.1 then (1 : ℂ) else 0) * EB w.2.2 z.2.2))) *
          (if z.2.2 = b₂ then U (z.1, z.2.1) (a₂, m₂) else 0) =
        if z.2.2 = b₂ then
          (∑ am' : A' × M,
            star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (z.1, z.2.1))) *
            U (z.1, z.2.1) (a₂, m₂) * EB b₁ b₂
        else 0 := by
      intro ⟨za, zm, zb⟩
      by_cases hzb : zb = b₂
      · subst hzb; simp only [ite_true]
        have hre : (∑ w : A' × (M × B),
              star (if w.2.2 = b₁ then U (w.1, w.2.1) (a₁, m₁) else 0) *
              (EA w.1 za * ((if w.2.1 = zm then (1 : ℂ) else 0) * EB w.2.2 zb))) =
            (∑ am' : A' × M,
              star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zm))) * EB b₁ zb := by
          rw [Fintype.sum_prod_type]
          have hw : ∀ wa : A',
              (∑ wmb : M × B,
                star (if wmb.2 = b₁ then U (wa, wmb.1) (a₁, m₁) else 0) *
                (EA wa za * ((if wmb.1 = zm then (1 : ℂ) else 0) * EB wmb.2 zb))) =
              ∑ wm : M,
                star (U (wa, wm) (a₁, m₁)) * (EA wa za * (if wm = zm then (1 : ℂ) else 0)) *
                  EB b₁ zb := by
            intro wa; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun wm _ => ?_
            rw [Finset.sum_eq_single b₁]
            · simp only [ite_true]; ring
            · intro wb _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          trans (∑ wa : A', ∑ wm : M,
              star (U (wa, wm) (a₁, m₁)) * (EA wa za * (if wm = zm then (1 : ℂ) else 0)) *
                EB b₁ zb)
          · exact Finset.sum_congr rfl fun wa _ => hw wa
          symm
          rw [Finset.sum_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun wa _ => Finset.sum_congr rfl fun wm _ => ?_
          simp [kroneckerMap_apply, Matrix.one_apply]
        rw [hre]; ring
      · simp [hzb]
    trans (∑ z : A' × (M × B),
        if z.2.2 = b₂ then
          (∑ am' : A' × M,
            star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (z.1, z.2.1))) *
            U (z.1, z.2.1) (a₂, m₂) * EB b₁ b₂
        else 0)
    · exact Finset.sum_congr rfl fun z _ => hL z
    rw [Fintype.sum_prod_type]
    have hzc : ∀ za : A',
        (∑ zmb : M × B,
          if zmb.2 = b₂ then
            (∑ am' : A' × M,
              star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zmb.1))) *
              U (za, zmb.1) (a₂, m₂) * EB b₁ b₂
          else 0) =
        ∑ zm : M,
          (∑ am' : A' × M,
            star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zm))) *
            U (za, zm) (a₂, m₂) * EB b₁ b₂ := by
      intro za; rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zm _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro zb _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    trans (∑ za : A', ∑ zm : M,
        (∑ am' : A' × M,
          star (U am' (a₁, m₁)) * ((EA ⊗ₖ (1 : Matrix M M ℂ)) am' (za, zm))) *
          U (za, zm) (a₂, m₂) * EB b₁ b₂)
    · exact Finset.sum_congr rfl fun za _ => hzc za
    symm
    rw [Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun za _ => Finset.sum_congr rfl fun zm _ => ?_
    simp [kroneckerMap_apply, Matrix.one_apply]
  calc ((EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) * (liftA U * pureState ψ * (liftA U)ᴴ)).trace
      = (((liftA U)ᴴ * (EA ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ EB)) * liftA U) * pureState ψ).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    _ = ((((Uᴴ * (EA ⊗ₖ (1 : Matrix M M ℂ)) * U) ⊗ₖ EB).submatrix assoc.symm assoc.symm) *
          pureState ψ).trace := by rw [hU]
    _ = _ := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, submatrix_apply]
        rw [← Equiv.sum_comp assoc]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Equiv.sum_comp assoc]
        refine Finset.sum_congr rfl fun j _ => by simp [assoc]

/-- Upper bound of Theorem C.1 (`main.tex:795-814`): for every `N : ℕ` and every ROT instance
`r : UntestedIdx N`, no cheating Alice strategy in parallel Protocol 4 can exceed `(2 + √2)/4`. -/
theorem protocolASRParallel_aliceCheatingProb_le (N : ℕ) (r₀ : UntestedIdx N) :
    asrParallelAliceCheatingProb N r₀ ≤ (2 + Real.sqrt 2) / 4 := by
  classical
  let _ : DecidableEq (ASRAParallel N) := (protocolASRParallel N).decEqA
  let _ : DecidableEq (ASRMsgParallel N) := (protocolASRParallel N).decEqM
  let _ : DecidableEq (ASRBParallel N) := (protocolASRParallel N).decEqB
  refine asrParallelAliceCheatingProb_le fun S => ?_
  let A' := Fin (S.ancDim + 1)
  let uA : Fin 3 → Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := S.unitaryA
  let uB : Fin 3 → Matrix (ASRMsgParallel N × ASRBParallel N)
      (ASRMsgParallel N × ASRBParallel N) ℂ := (protocolASRParallel N).unitaryB
  let U0 : Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := uA 0
  let ψ0 : EuclideanSpace ℂ (A' × ASRMsgParallel N) :=
    applyMat U0 (prodState S.initA (basisKet (defaultASRMsgParallel N)))
  have hnormψ0 : ‖ψ0‖ = 1 := by
    have hU0 : U0 ∈ unitaryGroup (A' × ASRMsgParallel N) ℂ := S.unitaryA_mem (0 : Fin 3)
    dsimp only [ψ0]
    rw [norm_applyMat hU0, norm_prodState, S.initA_norm, norm_basisKet, mul_one]
  let φ0 : QReg N →
      EuclideanSpace ℂ (A' × (TestSubset N × (TestAnn N × (UntestedIdx N → Bool)))) :=
    fun qDisc => WithLp.toLp 2 fun am2 => ψ0.ofLp (am2.1, (qDisc, am2.2))
  have hsum_φ0 : ∑ qDisc : QReg N, ‖φ0 qDisc‖ ^ 2 = 1 := by
    have hsq : ‖ψ0‖ ^ 2 = 1 := by rw [hnormψ0, one_pow]
    rw [← hsq, EuclideanSpace.norm_sq_eq]
    let e0 : (A' × ASRMsgParallel N) ≃
        (QReg N × (A' × (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))))) :=
      { toFun := fun ⟨a', q, m2⟩ => (q, (a', m2))
        invFun := fun ⟨q, a', m2⟩ => (a', (q, m2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun qDisc _ => ?_
    rw [EuclideanSpace.norm_sq_eq]; rfl
  let round0State : QReg N → (Fin N → Bool × Bool) → EuclideanSpace ℂ (A' × ASRMsgParallel N) :=
    fun qDisc x => WithLp.toLp 2 fun am =>
      (φ0 qDisc).ofLp (am.1, am.2.2) * (prodKet (fun i => asrPsi (x i))).ofLp am.2.1
  have hnorm_round0 : ∀ qDisc x, ‖round0State qDisc x‖ ^ 2 = ‖φ0 qDisc‖ ^ 2 := by
    intro qDisc x
    let e0 : (A' × ASRMsgParallel N) ≃
        (QReg N × (A' × (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))))) :=
      { toFun := fun ⟨a', q, m2⟩ => (q, (a', m2))
        invFun := fun ⟨q, a', m2⟩ => (a', (q, m2))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e0.symm, Fintype.sum_prod_type]
    simp only [e0, Equiv.coe_fn_symm_mk, round0State, norm_mul, mul_pow]
    have hfactor : ∀ q : QReg N,
        (∑ am2 : A' × (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))),
          ‖(φ0 qDisc).ofLp am2‖ ^ 2 * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2) =
        ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 * ‖φ0 qDisc‖ ^ 2 := by
      intro q; rw [← Finset.sum_mul, mul_comm, EuclideanSpace.norm_sq_eq]
    simp_rw [hfactor, ← Finset.sum_mul]
    have hp : ∑ q : QReg N, ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_prodKet_sq]; simp [norm_asrPsi]
    rw [hp, one_mul]
  let U2 : Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := uA 2
  let E2 : Bool → Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := fun g =>
    U2ᴴ * (S.measA.effect g ⊗ₖ (1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ)) * U2
  have hE2_psd : ∀ g, (E2 g).PosSemidef := fun g =>
    ((S.measA.posSemidef g).kronecker PosSemidef.one).conjTranspose_mul_mul_same U2
  have hE2_sum : E2 false + E2 true = 1 := by
    dsimp only [E2]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_kronecker]
    have hs := S.measA.sum_effect
    rw [Fintype.sum_bool, add_comm (S.measA.effect true)] at hs
    rw [hs, one_kronecker_one, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.mp (S.unitaryA_mem (2 : Fin 3))
  let projS : TestSubset N → Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ :=
    fun S_sub => Matrix.of fun am₁ am₂ => if am₁ = am₂ ∧ am₁.2.2.1 = S_sub then 1 else 0
  have hprojS_herm : ∀ S_sub, (projS S_sub)ᴴ = projS S_sub := by
    intro S_sub; ext x y
    simp only [conjTranspose_apply, projS, Matrix.of_apply]
    by_cases h : y = x ∧ y.2.2.1 = S_sub
    · rcases h with ⟨rfl, hy⟩; simp [hy]
    · have h' : ¬ (x = y ∧ x.2.2.1 = S_sub) := fun ⟨hxy, hx⟩ => h ⟨hxy.symm, hxy ▸ hx⟩
      simp [h, h']
  have hprojS_sq : ∀ S_sub, projS S_sub * projS S_sub = projS S_sub := by
    intro S_sub; ext x y
    simp only [Matrix.mul_apply, projS, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · by_cases h : x = y ∧ x.2.2.1 = S_sub
      · rcases h with ⟨rfl, hx⟩; simp [hx]
      · by_cases hx : x.2.2.1 = S_sub
        · have hxy : x ≠ y := fun hxy => h ⟨hxy, hx⟩
          simp [hx, hxy]
        · simp [hx]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hprojS_sum : ∑ S_sub : TestSubset N, projS S_sub = 1 := by
    ext x y
    simp only [Matrix.sum_apply, projS, Matrix.of_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp only [true_and, ite_true]
      rw [Finset.sum_eq_single x.2.2.1]
      · simp
      · intro S_sub _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hxy]
  let U1 : Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := uA 1
  let G : TestSubset N → TestAnn N → (UntestedIdx N → Bool) → Bool →
      Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := fun S_sub xS pRest g =>
    let X := permUnitary (asrParallelShiftEquiv A' xS pRest)
    U1ᴴ * projS S_sub * Xᴴ * E2 g * X * projS S_sub * U1
  let F : TestSubset N → Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ :=
    fun S_sub => U1ᴴ * projS S_sub * U1
  have hG_psd : ∀ S_sub xS pRest g, (G S_sub xS pRest g).PosSemidef := by
    intro S_sub xS pRest g
    let M := permUnitary (asrParallelShiftEquiv A' xS pRest) * projS S_sub * U1
    have hGM : G S_sub xS pRest g = Mᴴ * E2 g * M := by
      dsimp only [G, M]
      simp only [conjTranspose_mul, hprojS_herm S_sub, Matrix.mul_assoc]
    rw [hGM]
    exact (hE2_psd g).conjTranspose_mul_mul_same M
  have hG_sum : ∀ S_sub xS pRest, G S_sub xS pRest false + G S_sub xS pRest true = F S_sub := by
    intro S_sub xS pRest
    let X := permUnitary (asrParallelShiftEquiv A' xS pRest)
    have hXu : Xᴴ * X = 1 := mem_unitaryGroup_iff'.mp (permUnitary_mem_unitaryGroup _)
    calc G S_sub xS pRest false + G S_sub xS pRest true
        = U1ᴴ * projS S_sub * Xᴴ * (E2 false + E2 true) * X * projS S_sub * U1 := by
          dsimp only [G, X]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = U1ᴴ * projS S_sub * (Xᴴ * X) * projS S_sub * U1 := by
          rw [hE2_sum, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U1ᴴ * (projS S_sub * projS S_sub) * U1 := by
          rw [hXu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = F S_sub := by rw [hprojS_sq S_sub]
  have hF_sum : ∑ S_sub : TestSubset N, F S_sub = 1 := by
    dsimp only [F]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hprojS_sum, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.mp (S.unitaryA_mem (1 : Fin 3))
  let initState : EuclideanSpace ℂ (A' × (ASRMsgParallel N × ASRBParallel N)) :=
    prodState S.initA (prodState (basisKet (defaultASRMsgParallel N)) (asrParallelInitB N))
  let ψBefore2 : EuclideanSpace ℂ (A' × (ASRMsgParallel N × ASRBParallel N)) :=
    applyMat (liftB (uB 1))
      (applyMat (liftA U1)
        (applyMat (liftB (uB 0))
          (applyMat (liftA U0) initState)))
  have hψBefore2 : ∀ (am : A' × ASRMsgParallel N) (b : ASRBParallel N),
      ψBefore2.ofLp (am.1, am.2, b) =
        if b.2.2.2 = am.2.2.1 then
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
            (applyMat (permUnitary (asrParallelShiftEquiv A'
                (fun k => b.2.1 (testedIndex b.2.2.2 k))
                (fun r => b.2.2.1 (untestedIndex b.2.2.2 r))))
              (applyMat (projS b.2.2.2)
                (applyMat U1 (round0State b.1 b.2.1)))).ofLp am
        else 0 := by
    intro ⟨a', q, S_msg, xS, pRest⟩ ⟨qB, xB, pB, SB⟩
    have hR0 : ∀ (a' : A') (m' : ASRMsgParallel N) (b' : ASRBParallel N),
        (applyMat (liftA U0) initState).ofLp (a', m', b') =
          ψ0.ofLp (a', m') * (asrParallelInitB N).ofLp b' := by
      intro a₁ m₁ b₁
      simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, ψ0]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ am' : A' × ASRMsgParallel N,
          (∑ b' : ASRBParallel N,
            (if b₁ = b' then U0 (a₁, m₁) am' else 0) *
            initState.ofLp (am'.1, am'.2, b')) =
          U0 (a₁, m₁) am' *
            ((prodState S.initA (basisKet (defaultASRMsgParallel N))).ofLp am' *
              (asrParallelInitB N).ofLp b₁) := by
        intro am'
        rw [Finset.sum_eq_single b₁]
        · simp only [ite_true, initState, prodState_apply]; ring
        · intro b' _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2 : (∑ am' : A' × ASRMsgParallel N, ∑ b' : ASRBParallel N,
            (if b₁ = b' then U0 (a₁, m₁) am' else 0) *
            initState.ofLp (am'.1, am'.2, b')) =
          ∑ am' : A' × ASRMsgParallel N,
            U0 (a₁, m₁) am' *
              ((prodState S.initA (basisKet (defaultASRMsgParallel N))).ofLp am' *
                (asrParallelInitB N).ofLp b₁) :=
        Finset.sum_congr rfl fun am' _ => h1 am'
      have h3 : (∑ x : A', ∑ mb : ASRMsgParallel N × ASRBParallel N,
            (if b₁ = mb.2 then U0 (a₁, m₁) (x, mb.1) else 0) *
            initState.ofLp (x, mb)) =
          ∑ am' : A' × ASRMsgParallel N, ∑ b' : ASRBParallel N,
            (if b₁ = b' then U0 (a₁, m₁) am' else 0) *
            initState.ofLp (am'.1, am'.2, b') := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
      change (∑ x : A', ∑ mb : ASRMsgParallel N × ASRBParallel N,
          (if b₁ = mb.2 then U0 (a₁, m₁) (x, mb.1) else 0) *
          initState.ofLp (x, mb)) = _
      rw [h3, h2]
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun am' _ => by ring
    have hB0 : ∀ (a' : A') (m' : ASRMsgParallel N) (b' : ASRBParallel N),
        (applyMat (liftB (uB 0)) (applyMat (liftA U0) initState)).ofLp (a', m', b') =
          if b'.2.2.2 = defaultTestSubset N then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (round0State b'.1 b'.2.1).ofLp (a', m')
          else 0 := by
      intro a₁ m₁ ⟨qB₁, xB₁, pB₁, SB₁⟩
      have huB0 : uB 0 = permUnitary (asrParallelBobEquiv0 N) := by
        ext x y; simp [uB, protocolASRParallel_unitaryB, permUnitary_apply]
      rw [huB0, applyMat_liftB_permUnitary_apply]
      simp only [asrParallelBobEquiv0_symm_apply, hR0, asrParallelInitB_apply]
      dsimp only [round0State, φ0]
      split_ifs with hS0
      · simp [prodKet_apply]; ring
      · simp
    have hA1 : ∀ (a' : A') (m' : ASRMsgParallel N) (b' : ASRBParallel N),
        (applyMat (liftA U1) (applyMat (liftB (uB 0)) (applyMat (liftA U0) initState))).ofLp
          (a', m', b') =
        if b'.2.2.2 = defaultTestSubset N then
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
            (applyMat U1 (round0State b'.1 b'.2.1)).ofLp (a', m')
        else 0 := by
      intro a₁ m₁ b₁
      change (∑ z : A' × (ASRMsgParallel N × ASRBParallel N),
          liftA U1 (a₁, m₁, b₁) z *
          (applyMat (liftB (uB 0)) (applyMat (liftA U0) initState)).ofLp z) = _
      simp_rw [liftA_apply]
      have hre : (∑ z : A' × (ASRMsgParallel N × ASRBParallel N),
            (if b₁ = z.2.2 then U1 (a₁, m₁) (z.1, z.2.1) else 0) *
            (applyMat (liftB (uB 0)) (applyMat (liftA U0) initState)).ofLp z) =
          ∑ am' : A' × ASRMsgParallel N, ∑ b' : ASRBParallel N,
            (if b₁ = b' then U1 (a₁, m₁) am' else 0) *
            (applyMat (liftB (uB 0)) (applyMat (liftA U0) initState)).ofLp (am'.1, am'.2, b') := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hre]
      have hcol : ∀ am' : A' × ASRMsgParallel N,
          (∑ b' : ASRBParallel N,
            (if b₁ = b' then U1 (a₁, m₁) am' else 0) *
            (applyMat (liftB (uB 0)) (applyMat (liftA U0) initState)).ofLp (am'.1, am'.2, b')) =
          if b₁.2.2.2 = defaultTestSubset N then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (U1 (a₁, m₁) am' * (round0State b₁.1 b₁.2.1).ofLp am')
          else 0 := by
        intro am'
        rw [Finset.sum_eq_single b₁]
        · simp only [ite_true, hB0]
          split_ifs <;> ring
        · intro b' _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      trans (∑ am' : A' × ASRMsgParallel N,
          if b₁.2.2.2 = defaultTestSubset N then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (U1 (a₁, m₁) am' * (round0State b₁.1 b₁.2.1).ofLp am')
          else 0)
      · exact Finset.sum_congr rfl fun am' _ => hcol am'
      by_cases hS0 : b₁.2.2.2 = defaultTestSubset N
      · simp only [hS0, ite_true, ← Finset.mul_sum]
        rfl
      · simp [hS0]
    have huB1 : uB 1 = permUnitary (asrParallelBobEquiv1 N) := by
      ext x y
      simp [uB, protocolASRParallel_unitaryB, permUnitary_apply, show (1 : Fin 3) ≠ 0 by decide]
    dsimp only [ψBefore2]
    rw [huB1, applyMat_liftB_permUnitary_apply]
    simp only [asrParallelBobEquiv1_symm_apply]
    rw [hA1]
    dsimp only
    have hsw : Equiv.swap (defaultTestSubset N) S_msg SB = defaultTestSubset N ↔ SB = S_msg := by
      constructor
      · intro h; have := congrArg (Equiv.swap (defaultTestSubset N) S_msg) h; simpa using this
      · intro h; subst h; simp
    simp only [hsw]
    by_cases hSB : SB = S_msg
    · subst hSB; simp only [ite_true]
      congr 1; symm
      rw [applyMat_permUnitary_apply]
      simp only [asrParallelShiftEquiv, Equiv.coe_fn_symm_mk]
      rw [applyMat_apply, mulVec, dotProduct]
      simp only [projS, Matrix.of_apply]
      rw [Finset.sum_eq_single
        (a', (q, SB, (xorTestAnn xS (fun k => xB (testedIndex SB k)),
          xorUntested pRest (fun r => pB (untestedIndex SB r)))))]
      · simp
      · intro z _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp [hSB]
  let ψf : EuclideanSpace ℂ (A' × (ASRMsgParallel N × ASRBParallel N)) :=
    (protocolASRParallel N).aliceCheatState S
  have hψf : ψf = applyMat (liftA U2) ψBefore2 := by
    dsimp only [ψf]
    rw [TwoPartyProtocol.aliceCheatState_eq]
    have hinit : (protocolASRParallel N).initM =
        basisKet (defaultASRMsgParallel N) := rfl
    change runRounds 3 uA uB
        (prodState S.initA (prodState (protocolASRParallel N).initM (asrParallelInitB N))) = _
    rw [hinit, runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
    have huB2 : uB (Fin.last 2) = 1 := by
      simp [uB, protocolASRParallel_unitaryB]; rfl
    have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
    have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
    have h2eq : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [huB2, liftB_one, applyMat_one, h11, h00, h2eq]
  have hprob_sum : ∀ (g : Bool),
      (∑ y : UntestedIdx N → Bool, if y r₀ = g then
        (protocolASRParallel N).aliceCheatProb S g y else 0) =
      (((S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
          (∑ y : UntestedIdx N → Bool, if y r₀ = g then (asrParallelMeasB N).effect y else 0))) *
        pureState ψf).trace).re := by
    intro g
    have hsum_eff :
        (∑ y : UntestedIdx N → Bool, if y r₀ = g then
          (S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
            (asrParallelMeasB N).effect y)) else 0) =
        S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
          (∑ y : UntestedIdx N → Bool, if y r₀ = g then (asrParallelMeasB N).effect y else 0)) := by
      ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply]
      have hite : ∀ y : UntestedIdx N → Bool,
          (if y r₀ = g then
            S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
              (asrParallelMeasB N).effect y)
          else 0) (a₁, m₁, b₁) (a₂, m₂, b₂) =
          S.measA.effect g a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) *
            (if y r₀ = g then (asrParallelMeasB N).effect y b₁ b₂ else 0)) := fun y => by
        by_cases hy : y r₀ = g
        · simp [hy, kroneckerMap_apply, Matrix.one_apply]
        · simp [hy]
      simp_rw [hite, ← Finset.mul_sum, Matrix.one_apply]
      congr 2
      exact Finset.sum_congr rfl fun c _ => by split_ifs <;> rfl
    have hprob_eq : ∀ y : UntestedIdx N → Bool,
        (protocolASRParallel N).aliceCheatProb S g y =
        (((S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
          (asrParallelMeasB N).effect y)) * pureState ψf).trace).re := by
      intro y
      rw [TwoPartyProtocol.aliceCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
        jointPOVM_effect]
      rfl
    simp_rw [hprob_eq]
    have hite_re : ∀ y : UntestedIdx N → Bool,
        (if y r₀ = g then
          (((S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
            (asrParallelMeasB N).effect y)) * pureState ψf).trace).re
        else 0) =
        (((if y r₀ = g then
          (S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
            (asrParallelMeasB N).effect y)) else 0) * pureState ψf).trace).re := fun y => by
      split_ifs <;> simp
    simp_rw [hite_re, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, hsum_eff]
  have hEB_apply : ∀ (g : Bool) (b₁ b₂ : ASRBParallel N),
      (∑ y : UntestedIdx N → Bool, if y r₀ = g then (asrParallelMeasB N).effect y else 0) b₁ b₂ =
      if b₁ = b₂ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r₀))
          (b₁.2.2.1 (untestedIndex b₁.2.2.2 r₀)) = g then 1 else 0 := by
    intro g b₁ b₂
    have hmeasB : ∀ y : UntestedIdx N → Bool,
        (asrParallelMeasB N).effect y b₁ b₂ =
          if b₁ = b₂ ∧ (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) = y then 1 else 0 := fun y => by
      rw [asrParallelMeasB_eq]
      exact @povm_basis_map_effect (ASRBParallel N) (UntestedIdx N → Bool) _ (Classical.decEq _)
        _ _ _ y b₁ b₂
    have hite0 : ∀ y : UntestedIdx N → Bool,
        (if y r₀ = g then (asrParallelMeasB N).effect y else 0) b₁ b₂ =
          if y r₀ = g then
            if b₁ = b₂ ∧ (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) = y then 1 else 0
          else 0 := fun y => by
      by_cases hy : y r₀ = g
      · simp [hy, hmeasB]
      · simp [hy]
    simp only [Matrix.sum_apply]
    simp_rw [hite0]
    by_cases h12 : b₁ = b₂
    · subst h12
      by_cases hb : selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r₀))
          (b₁.2.2.1 (untestedIndex b₁.2.2.2 r₀)) = g
      · simp only [hb, and_self, ↓reduceIte]
        rw [Finset.sum_eq_single (fun r =>
            selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2 r)))]
        · simp [hb]
        · intro y _ hne
          by_cases hy : y r₀ = g
          · simp [hy, Ne.symm hne]
          · simp [hy]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hb, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy : y r₀ = g
        · have hne : (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) ≠ y := fun h => by
            have := congrFun h r₀; exact hb (this.trans hy)
          simp [hy, hne]
        · simp [hy]
    · simp only [h12, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun y _ => by
        by_cases hy : y r₀ = g
        · simp [hy]
        · simp [hy]
  have htrace_eval : ∀ (g : Bool),
      (((S.measA.effect g ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
          (∑ y : UntestedIdx N → Bool, if y r₀ = g then (asrParallelMeasB N).effect y else 0))) *
        pureState ψf).trace).re =
      ((8 : ℝ) ^ N)⁻¹ *
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool, ∑ S_sub : TestSubset N,
          ∑ qDisc : QReg N,
            if selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀)) = g then
              (star (round0State qDisc x).ofLp ⬝ᵥ
                (G S_sub (fun k => x (testedIndex S_sub k))
                  (fun r => p (untestedIndex S_sub r)) g *ᵥ
                  (round0State qDisc x).ofLp)).re
            else 0 := by
    intro g
    let EB := ∑ y : UntestedIdx N → Bool, if y r₀ = g then (asrParallelMeasB N).effect y else 0
    have hroll : ((S.measA.effect g ⊗ₖ
          ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ EB)) *
          pureState ψf).trace =
        ((E2 g ⊗ₖ EB) * (pureState ψBefore2).submatrix
          (fun p : (A' × ASRMsgParallel N) × ASRBParallel N => (p.1.1, p.1.2, p.2))
          (fun p : (A' × ASRMsgParallel N) × ASRBParallel N => (p.1.1, p.1.2, p.2))).trace := by
      rw [hψf, pureState_applyMat]
      exact trace_kronecker_liftA_conj_par U2 (S.measA.effect g) EB ψBefore2
    rw [hroll]
    have htr_sub :
        ((E2 g ⊗ₖ EB) * (pureState ψBefore2).submatrix
          (fun p : (A' × ASRMsgParallel N) × ASRBParallel N => (p.1.1, p.1.2, p.2))
          (fun p : (A' × ASRMsgParallel N) × ASRBParallel N => (p.1.1, p.1.2, p.2))).trace =
        ∑ b : ASRBParallel N,
          if selectBit (b.2.1 (untestedIndex b.2.2.2 r₀))
              (b.2.2.1 (untestedIndex b.2.2.2 r₀)) = g then
            star (fun am => ψBefore2.ofLp (am.1, am.2, b)) ⬝ᵥ
              (E2 g *ᵥ (fun am => ψBefore2.ofLp (am.1, am.2, b)))
          else 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
        submatrix_apply, pureState_apply, dotProduct, mulVec, Pi.star_apply]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hterm : ∀ am₁ : A' × ASRMsgParallel N,
          (∑ x : (A' × ASRMsgParallel N) × ASRBParallel N,
            (E2 g am₁ x.1 * EB b x.2) *
              (ψBefore2.ofLp (x.1.1, x.1.2, x.2) * star (ψBefore2.ofLp (am₁.1, am₁.2, b)))) =
          if selectBit (b.2.1 (untestedIndex b.2.2.2 r₀))
              (b.2.2.1 (untestedIndex b.2.2.2 r₀)) = g then
            star (ψBefore2.ofLp (am₁.1, am₁.2, b)) *
              ∑ am₂ : A' × ASRMsgParallel N, E2 g am₁ am₂ * ψBefore2.ofLp (am₂.1, am₂.2, b)
          else 0 := by
        intro am₁
        rw [Fintype.sum_prod_type]
        have hcol : ∀ am₂ : A' × ASRMsgParallel N,
            (∑ b₂ : ASRBParallel N, (E2 g am₁ am₂ * EB b b₂) *
              (ψBefore2.ofLp (am₂.1, am₂.2, b₂) * star (ψBefore2.ofLp (am₁.1, am₁.2, b)))) =
            if selectBit (b.2.1 (untestedIndex b.2.2.2 r₀))
                (b.2.2.1 (untestedIndex b.2.2.2 r₀)) = g then
              star (ψBefore2.ofLp (am₁.1, am₁.2, b)) *
                (E2 g am₁ am₂ * ψBefore2.ofLp (am₂.1, am₂.2, b))
            else 0 := by
          intro am₂
          rw [Finset.sum_eq_single b]
          · by_cases hsel : selectBit (b.2.1 (untestedIndex b.2.2.2 r₀))
                (b.2.2.1 (untestedIndex b.2.2.2 r₀)) = g
            · have hEB1 : EB b b = 1 := by simp [EB, hEB_apply, hsel]
              simp only [hsel, ite_true, hEB1, mul_one]; ring
            · have hEB0 : EB b b = 0 := by simp [EB, hEB_apply, hsel]
              simp only [hsel, ite_false, hEB0, mul_zero, zero_mul]
          · intro b₂ _ hne
            have h0 : EB b b₂ = 0 := by simp [EB, hEB_apply, hne.symm]
            simp [h0]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol]
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      simp_rw [hterm]
      split_ifs <;> simp
    rw [htr_sub]
    let eB : ASRBParallel N ≃
        ((Fin N → Bool × Bool) × (Fin N → Bool) × TestSubset N × QReg N) :=
      { toFun := fun ⟨qB, x, p, S_sub⟩ => (x, p, S_sub, qB)
        invFun := fun ⟨x, p, S_sub, qB⟩ => (qB, x, p, S_sub)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type]
    have hre_inner : ∀ (x : Fin N → Bool × Bool) (p : Fin N → Bool)
        (S_sub : TestSubset N) (qDisc : QReg N),
        star (fun am => ψBefore2.ofLp (am.1, am.2, (qDisc, x, p, S_sub))) ⬝ᵥ
          (E2 g *ᵥ (fun am => ψBefore2.ofLp (am.1, am.2, (qDisc, x, p, S_sub)))) =
        (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G S_sub (fun k => x (testedIndex S_sub k))
              (fun r => p (untestedIndex S_sub r)) g *ᵥ (round0State qDisc x).ofLp)) := by
      intro x p S_sub qDisc
      let xS := fun k => x (testedIndex S_sub k)
      let pRest := fun r => p (untestedIndex S_sub r)
      let X := permUnitary (asrParallelShiftEquiv A' xS pRest)
      let v : A' × ASRMsgParallel N → ℂ := (X * projS S_sub * U1) *ᵥ (round0State qDisc x).ofLp
      have hv_eq : (fun am => ψBefore2.ofLp (am.1, am.2, (qDisc, x, p, S_sub))) =
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ • v := by
        funext am
        rw [hψBefore2 am (qDisc, x, p, S_sub), Pi.smul_apply, smul_eq_mul]
        have hv_apply : v am =
            (applyMat X (applyMat (projS S_sub) (applyMat U1 (round0State qDisc x)))).ofLp am := by
          dsimp only [v]
          have ha : ∀ (M : Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ)
              (w : EuclideanSpace ℂ (A' × ASRMsgParallel N)),
              (applyMat M w).ofLp = M *ᵥ w.ofLp := fun M w => funext fun i => applyMat_apply M w i
          rw [ha, ha, ha, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        dsimp only
        by_cases hS : S_sub = am.2.2.1
        · simp only [hS, ite_true]
          rw [← hS]
          exact congrArg (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ·) hv_apply.symm
        · simp only [hS, ite_false]
          have hv0 : v am = 0 := by
            rw [hv_apply, applyMat_permUnitary_apply]
            simp only [asrParallelShiftEquiv, Equiv.coe_fn_symm_mk]
            simp only [applyMat_apply, mulVec, dotProduct, projS, Matrix.of_apply]
            refine Finset.sum_eq_zero fun z _ => ?_
            by_cases hz : (am.1, am.2.1, am.2.2.1, xorTestAnn am.2.2.2.1 xS,
                xorUntested am.2.2.2.2 pRest) = z
            · subst hz; simp [Ne.symm hS]
            · simp [hz]
          rw [hv0, mul_zero]
      rw [hv_eq]
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, star_smul, smul_eq_mul]
      have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
      have hc : (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
            star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (le_of_lt h8pos)]
      have hmat : (X * projS S_sub * U1)ᴴ * E2 g * (X * projS S_sub * U1) =
          G S_sub xS pRest g := by
        dsimp only [G, X]
        simp only [conjTranspose_mul, hprojS_herm S_sub, Matrix.mul_assoc]
      rw [← mul_assoc, hc]
      dsimp only [v]
      rw [star_mulVec_dotProduct_mulVec_par, hmat]
    simp_rw [Fintype.sum_prod_type]
    have hrewrite :
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool, ∑ S_sub : TestSubset N,
          ∑ qDisc : QReg N,
            if selectBit ((eB.symm (x, p, S_sub, qDisc)).2.1
                (untestedIndex (eB.symm (x, p, S_sub, qDisc)).2.2.2 r₀))
                ((eB.symm (x, p, S_sub, qDisc)).2.2.1
                  (untestedIndex (eB.symm (x, p, S_sub, qDisc)).2.2.2 r₀)) = g then
              star (fun am => ψBefore2.ofLp (am.1, am.2, eB.symm (x, p, S_sub, qDisc))) ⬝ᵥ
                (E2 g *ᵥ (fun am => ψBefore2.ofLp (am.1, am.2, eB.symm (x, p, S_sub, qDisc))))
            else 0) =
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool, ∑ S_sub : TestSubset N,
          ∑ qDisc : QReg N,
            if selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀)) = g then
              (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
                (star (round0State qDisc x).ofLp ⬝ᵥ
                  (G S_sub (fun k => x (testedIndex S_sub k))
                    (fun r => p (untestedIndex S_sub r)) g *ᵥ (round0State qDisc x).ofLp))
            else 0 := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun S_sub _ => Finset.sum_congr rfl fun qDisc _ => ?_
      dsimp only [eB, Equiv.coe_fn_symm_mk]
      rw [hre_inner x p S_sub qDisc]
    rw [hrewrite, Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S_sub _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun qDisc _ => ?_
    split_ifs
    · rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
    · simp
  have hS_total : asrParallelAliceSuccessProb N r₀ S =
      ((8 : ℝ) ^ N)⁻¹ * ∑ S_sub : TestSubset N, ∑ qDisc : QReg N,
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
              (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
              (round0State qDisc x).ofLp)).re := by
    have hsplit : asrParallelAliceSuccessProb N r₀ S =
        (∑ y : UntestedIdx N → Bool, if y r₀ = false then
          (protocolASRParallel N).aliceCheatProb S false y else 0) +
        (∑ y : UntestedIdx N → Bool, if y r₀ = true then
          (protocolASRParallel N).aliceCheatProb S true y else 0) := by
      dsimp only [asrParallelAliceSuccessProb]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      cases y r₀ <;> simp
    rw [hsplit, hprob_sum false, hprob_sum true, htrace_eval false, htrace_eval true,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have hcomb : ∀ x : Fin N → Bool × Bool,
        (∑ p : Fin N → Bool, ∑ S_sub : TestSubset N, ∑ qDisc : QReg N,
          if selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀)) = false then
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G S_sub (fun k => x (testedIndex S_sub k))
                (fun r => p (untestedIndex S_sub r)) false *ᵥ
                (round0State qDisc x).ofLp)).re
          else 0) +
        (∑ p : Fin N → Bool, ∑ S_sub : TestSubset N, ∑ qDisc : QReg N,
          if selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀)) = true then
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G S_sub (fun k => x (testedIndex S_sub k))
                (fun r => p (untestedIndex S_sub r)) true *ᵥ
                (round0State qDisc x).ofLp)).re
          else 0) =
        ∑ p : Fin N → Bool, ∑ S_sub : TestSubset N, ∑ qDisc : QReg N,
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
              (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
              (round0State qDisc x).ofLp)).re := by
      intro x
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S_sub _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun qDisc _ => ?_
      cases selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀)) <;> simp
    simp_rw [hcomb]
    rw [Finset.sum_comm]
    have hsw : ∀ S_sub : TestSubset N,
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool, ∑ qDisc : QReg N,
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
              (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
              (round0State qDisc x).ofLp)).re) =
        ∑ qDisc : QReg N, ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ
            (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
              (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
              (round0State qDisc x).ofLp)).re := by
      intro S_sub
      have h1 : ∀ x : Fin N → Bool × Bool,
          (∑ p : Fin N → Bool, ∑ qDisc : QReg N,
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
                (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
                (round0State qDisc x).ofLp)).re) =
          ∑ qDisc : QReg N, ∑ p : Fin N → Bool,
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
                (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
                (round0State qDisc x).ofLp)).re := fun x => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    calc ∑ p : Fin N → Bool, ∑ x : Fin N → Bool × Bool, ∑ S_sub : TestSubset N,
          ∑ qDisc : QReg N,
            (star (round0State qDisc x).ofLp ⬝ᵥ
              (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
                (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
                (round0State qDisc x).ofLp)).re
        = ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool, ∑ S_sub : TestSubset N,
            ∑ qDisc : QReg N, _ := Finset.sum_comm
      _ = ∑ x : Fin N → Bool × Bool, ∑ S_sub : TestSubset N, ∑ p : Fin N → Bool,
            ∑ qDisc : QReg N, _ := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ S_sub : TestSubset N, ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            ∑ qDisc : QReg N, _ := Finset.sum_comm
      _ = ∑ S_sub : TestSubset N, ∑ qDisc : QReg N, ∑ x : Fin N → Bool × Bool,
            ∑ p : Fin N → Bool, _ := by
          refine Finset.sum_congr rfl fun S_sub _ => hsw S_sub
  rw [hS_total]
  have hper : ∀ (S_sub : TestSubset N) (qDisc : QReg N),
      (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
        (star (round0State qDisc x).ofLp ⬝ᵥ
          (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
            (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
            (round0State qDisc x).ofLp)).re) ≤
      ((2 + Real.sqrt 2) / 4) *
        ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re :=
    fun S_sub qDisc => protocolASRParallel_alice_per_qS (φ0 qDisc) S_sub r₀ (G S_sub) (F S_sub)
      (hG_psd S_sub) (hG_sum S_sub)
  have hF_eval : ∀ (qDisc : QReg N) (x : Fin N → Bool × Bool),
      (∑ S_sub : TestSubset N,
        (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re) =
      ‖φ0 qDisc‖ ^ 2 := by
    intro qDisc x
    rw [← Complex.re_sum]
    have hs : (∑ S_sub : TestSubset N,
          star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)) =
        star (round0State qDisc x).ofLp ⬝ᵥ
          ((∑ S_sub : TestSubset N, F S_sub) *ᵥ (round0State qDisc x).ofLp) := by
      simp only [dotProduct, mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun am₁ _ => Finset.sum_comm
    rw [hs, hF_sum, Matrix.one_mulVec]
    have hnorm_c : star (round0State qDisc x).ofLp ⬝ᵥ (round0State qDisc x).ofLp =
        ((‖round0State qDisc x‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]; push_cast
      refine Finset.sum_congr rfl fun am _ => by
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
    rw [hnorm_c, Complex.ofReal_re, hnorm_round0]
  have hF_total :
      (∑ S_sub : TestSubset N, ∑ qDisc : QReg N, ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
        (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re) =
      (8 : ℝ) ^ N := by
    have h1 :
        (∑ S_sub : TestSubset N, ∑ qDisc : QReg N, ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re) =
        ∑ qDisc : QReg N, ∑ S_sub : TestSubset N, ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re :=
      Finset.sum_comm
    have h2 : ∀ qDisc : QReg N,
        (∑ S_sub : TestSubset N, ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
          (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re) =
        ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool, ∑ S_sub : TestSubset N,
          (star (round0State qDisc x).ofLp ⬝ᵥ (F S_sub *ᵥ (round0State qDisc x).ofLp)).re := by
      intro qDisc
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [h1]
    simp_rw [h2, hF_eval]
    have hq : ∀ qDisc : QReg N,
        (∑ _x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool, ‖φ0 qDisc‖ ^ 2) =
          (8 : ℝ) ^ N * ‖φ0 qDisc‖ ^ 2 := by
      intro qDisc
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← mul_pow]
      norm_num
    simp_rw [hq, ← Finset.mul_sum, hsum_φ0, mul_one]
  have hsum_le :
      (∑ S_sub : TestSubset N, ∑ qDisc : QReg N, ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
        (star (round0State qDisc x).ofLp ⬝ᵥ
          (G S_sub (fun k => x (testedIndex S_sub k)) (fun r => p (untestedIndex S_sub r))
            (selectBit (x (untestedIndex S_sub r₀)) (p (untestedIndex S_sub r₀))) *ᵥ
            (round0State qDisc x).ofLp)).re) ≤
      ((2 + Real.sqrt 2) / 4) * ((8 : ℝ) ^ N) := by
    calc _ ≤ ∑ S_sub : TestSubset N, ∑ qDisc : QReg N,
            ((2 + Real.sqrt 2) / 4) *
              ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
                (star (round0State qDisc x).ofLp ⬝ᵥ
                  (F S_sub *ᵥ (round0State qDisc x).ofLp)).re :=
          Finset.sum_le_sum fun S_sub _ => Finset.sum_le_sum fun qDisc _ => hper S_sub qDisc
      _ = ((2 + Real.sqrt 2) / 4) *
            ∑ S_sub : TestSubset N, ∑ qDisc : QReg N,
              ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
                (star (round0State qDisc x).ofLp ⬝ᵥ
                  (F S_sub *ᵥ (round0State qDisc x).ofLp)).re := by
          simp_rw [← Finset.mul_sum]
      _ = ((2 + Real.sqrt 2) / 4) * ((8 : ℝ) ^ N) := by rw [hF_total]
  calc ((8 : ℝ) ^ N)⁻¹ * _
      ≤ ((8 : ℝ) ^ N)⁻¹ * (((2 + Real.sqrt 2) / 4) * ((8 : ℝ) ^ N)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 + Real.sqrt 2) / 4 := by
        have h8 : (8 : ℝ) ^ N ≠ 0 := by positivity
        field_simp


end Papers.arxiv_2507_04015
