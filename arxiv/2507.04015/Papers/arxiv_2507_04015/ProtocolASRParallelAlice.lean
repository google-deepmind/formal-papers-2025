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


public import Papers.arxiv_2507_04015.ProtocolASRParallelAliceUpper
import Papers.arxiv_2507_04015.ProtocolASRAliceUpper

/-!
# Cheating Alice Analysis for Parallel Protocol 4 (Theorem C.1)

Proves Theorem C.1 (`main.tex:795-814`) for the literal `N - ⌊√N⌋`-instance parallel formulation
`protocolASRParallel N` of Protocol 4: for **every** `N : ℕ` and **every** produced ROT instance
`r : UntestedIdx N`, dishonest Alice's optimal cheating probability is
`P_A^* = (2 + √2)/4 = cos²(π/8)`.

## Main results

* `protocolASRParallel_aliceCheatingProb_ge`: `(2 + √2)/4 ≤ asrParallelAliceCheatingProb N r`.
* `protocolASRParallel_aliceCheatingProb`: `asrParallelAliceCheatingProb N r = (2 + √2)/4`.
* `protocolASRParallel_aliceCheatingProb_cos`: `asrParallelAliceCheatingProb N r = cos²(π/8)`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-- Lower bound of Theorem C.1 (`main.tex:795-814`): for every `N : ℕ` and every ROT instance
`r₀ : UntestedIdx N`, cheating Alice achieves `(2 + √2)/4` via the Helstrom measurement on
site `untestedIndex S r₀`. -/
theorem protocolASRParallel_aliceCheatingProb_ge (N : ℕ) (r₀ : UntestedIdx N) :
    (2 + Real.sqrt 2) / 4 ≤ asrParallelAliceCheatingProb N r₀ := by
  classical
  let _ : DecidableEq (ASRAParallel N) := (protocolASRParallel N).decEqA
  let _ : DecidableEq (ASRMsgParallel N) := (protocolASRParallel N).decEqM
  let _ : DecidableEq (ASRBParallel N) := (protocolASRParallel N).decEqB
  let S0 := defaultTestSubset N
  let j0 : Fin N := untestedIndex S0 r₀
  let A' := QReg N × Bool
  let swapQ : (A' × ASRMsgParallel N) ≃ (A' × ASRMsgParallel N) :=
    { toFun := fun ⟨⟨qA, pA⟩, ⟨qM, S_sub, xp⟩⟩ => ((qM, pA), (qA, S_sub, xp))
      invFun := fun ⟨⟨qA, pA⟩, ⟨qM, S_sub, xp⟩⟩ => ((qM, pA), (qA, S_sub, xp))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
  let copyP : (A' × ASRMsgParallel N) ≃ (A' × ASRMsgParallel N) :=
    { toFun := fun ⟨⟨qA, pA⟩, ⟨qM, S_sub, xS, pM⟩⟩ =>
        ((qA, xor pA (pM r₀)), (qM, S_sub, xS, pM))
      invFun := fun ⟨⟨qA, pA⟩, ⟨qM, S_sub, xS, pM⟩⟩ =>
        ((qA, xor pA (pM r₀)), (qM, S_sub, xS, pM))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by simp }
  let sitePOVM (p : Bool) (g : Bool) : Matrix QubitPair QubitPair ℂ :=
    if g then (1 : Matrix QubitPair QubitPair ℂ) - pureState (asrAliceOptKet p)
    else pureState (asrAliceOptKet p)
  have hsite_psd : ∀ p g, (sitePOVM p g).PosSemidef := by
    intro p g
    cases g
    · exact posSemidef_pureState _
    · let ψ := asrAliceOptKet p
      have hsq : pureState ψ * pureState ψ = pureState ψ := by
        ext u v; simp only [Matrix.mul_apply, pureState_apply]
        have h1 : (∑ k : QubitPair,
              (ψ.ofLp u * star (ψ.ofLp k)) * (ψ.ofLp k * star (ψ.ofLp v))) =
            (ψ.ofLp u * star (ψ.ofLp v)) * ∑ k : QubitPair, ψ.ofLp k * star (ψ.ofLp k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        have hn : ∑ k : QubitPair, ψ.ofLp k * star (ψ.ofLp k) = 1 := by
          have hn0 : ‖ψ‖ ^ 2 = 1 := by rw [norm_asrAliceOptKet p, one_pow]
          have hC := congrArg Complex.ofReal hn0
          rw [EuclideanSpace.norm_sq_eq] at hC; push_cast at hC
          convert hC using 1
          refine Finset.sum_congr rfl fun k _ => by rw [Complex.star_def, Complex.mul_conj']
        rw [hn, mul_one]
      have hsub : (1 : Matrix QubitPair QubitPair ℂ) - pureState ψ =
          ((1 : Matrix QubitPair QubitPair ℂ) - pureState ψ)ᴴ *
            ((1 : Matrix QubitPair QubitPair ℂ) - pureState ψ) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          (posSemidef_pureState ψ).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq, sub_self, sub_zero]
      dsimp only [sitePOVM, ite_true]
      rw [hsub]
      exact Matrix.posSemidef_conjTranspose_mul_self _
  let qEff (p g : Bool) : Matrix (QReg N) (QReg N) ℂ :=
    tensorMat fun i => if i = j0 then sitePOVM p g else 1
  let measA' : POVM Bool A' :=
    { effect := fun g => Matrix.of fun a₁ a₂ => if a₁.2 = a₂.2 then qEff a₁.2 g a₁.1 a₂.1 else 0
      posSemidef := fun g => by
        have hblk : (Matrix.of fun a₁ a₂ : A' =>
              if a₁.2 = a₂.2 then qEff a₁.2 g a₁.1 a₂.1 else 0) =
            ∑ p : Bool, (qEff p g ⊗ₖ pureState (basisKet p)) := by
          ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
          simp only [Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
            basisKet_apply]
          by_cases hp : p₁ = p₂
          · subst hp; simp only [ite_true]; symm
            rw [Finset.sum_eq_single p₁]
            · simp
            · intro p _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hp, ite_false]; symm
            refine Finset.sum_eq_zero fun p _ => ?_
            by_cases h1 : p₁ = p
            · subst h1; simp [Ne.symm hp]
            · simp [h1]
        rw [hblk]
        refine Matrix.posSemidef_sum Finset.univ fun p _ => ?_
        refine (tensorMat_posSemidef fun i => ?_).kronecker (posSemidef_pureState _)
        split_ifs
        · exact hsite_psd p g
        · exact PosSemidef.one
      sum_effect := by
        ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
        simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool]
        by_cases hp : p₁ = p₂
        · subst hp; simp only [ite_true, Prod.mk.injEq, and_true]
          have hq : qEff p₁ true + qEff p₁ false = 1 := by
            dsimp only [qEff]
            have hadd : (1 : Matrix (QReg N) (QReg N) ℂ) =
                tensorMat fun i => if i = j0 then sitePOVM p₁ true + sitePOVM p₁ false else 1 := by
              rw [← tensorMat_one N]
              congr 1; funext i
              split_ifs
              · simp [sitePOVM]
              · rfl
            rw [hadd]
            ext u v
            simp only [Matrix.add_apply, tensorMat_apply]
            have hspl : ∀ (g : Bool),
                (∏ i : Fin N, (if i = j0 then sitePOVM p₁ g else 1) (u i) (v i)) =
                sitePOVM p₁ g (u j0) (v j0) *
                  ∏ i : { i : Fin N // i ≠ j0 }, (1 : Matrix QubitPair QubitPair ℂ)
                    (u i.1) (v i.1) := by
              intro g
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
              simp only [↓reduceIte]
              congr 1
              let emb : { i : Fin N // i ≠ j0 } ≃ { i : Fin N // i ∈ Finset.univ.erase j0 } :=
                { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
                  invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_erase.mp hi).1⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              rw [← Finset.prod_attach (Finset.univ.erase j0), ← Equiv.prod_comp emb.symm]
              refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
              have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
              have hemb : (emb.symm ⟨i, hi⟩).1 = i := rfl
              simp only [hne, ↓reduceIte]
              exact congrArg₂ _ (congrArg u hemb.symm) (congrArg v hemb.symm)
            rw [hspl true, hspl false, ← add_mul]
            have h2 : (∏ i : Fin N,
                (if i = j0 then sitePOVM p₁ true + sitePOVM p₁ false else 1) (u i) (v i)) =
                (sitePOVM p₁ true (u j0) (v j0) + sitePOVM p₁ false (u j0) (v j0)) *
                  ∏ i : { i : Fin N // i ≠ j0 }, (1 : Matrix QubitPair QubitPair ℂ)
                    (u i.1) (v i.1) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
              simp only [↓reduceIte]
              congr 1
              let emb : { i : Fin N // i ≠ j0 } ≃ { i : Fin N // i ∈ Finset.univ.erase j0 } :=
                { toFun := fun ⟨i, hi⟩ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
                  invFun := fun ⟨i, hi⟩ => ⟨i, (Finset.mem_erase.mp hi).1⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨_, _⟩ => rfl }
              rw [← Finset.prod_attach (Finset.univ.erase j0), ← Equiv.prod_comp emb.symm]
              refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
              have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
              have hemb : (emb.symm ⟨i, hi⟩).1 = i := rfl
              simp only [hne, ↓reduceIte]
              exact congrArg₂ _ (congrArg u hemb.symm) (congrArg v hemb.symm)
            rw [h2]
          have h := congrFun (congrFun hq q₁) q₂
          simpa only [Matrix.add_apply, Matrix.one_apply] using h
        · have hne : (q₁, p₁) ≠ (q₂, p₂) := fun h => hp (Prod.mk.inj h).2
          simp [hp, hne] }
  let initA' : EuclideanSpace ℂ A' := prodState (basisKet (fun _ : Fin N => (false, false)))
    (basisKet false)
  have hinitA' : ‖initA'‖ = 1 := by
    rw [norm_prodState, norm_basisKet, norm_basisKet, mul_one]
  let uA' : Fin 3 → Matrix (A' × ASRMsgParallel N) (A' × ASRMsgParallel N) ℂ := fun r =>
    if r = 0 then 1 else if r = 1 then permUnitary swapQ else permUnitary copyP
  have huA' : ∀ r, uA' r ∈ unitaryGroup (A' × ASRMsgParallel N) ℂ := fun r => by
    by_cases h0 : r = 0
    · simp only [uA', h0, ite_true]; exact one_mem _
    · by_cases h1 : r = 1
      · subst h1; simp only [uA', show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
        exact permUnitary_mem_unitaryGroup swapQ
      · simp only [uA', h0, h1, ite_false]; exact permUnitary_mem_unitaryGroup copyP
  let S := CheatingAlice.ofFintype (protocolASRParallel N) A' initA' hinitA' uA' huA' measA'
  have hS_eq : asrParallelAliceSuccessProb N r₀ S = (2 + Real.sqrt 2) / 4 := by
    let ψfin : EuclideanSpace ℂ (A' × (ASRMsgParallel N × ASRBParallel N)) :=
      runRounds 3 uA' (protocolASRParallel N).unitaryB
        (prodState initA' (prodState (protocolASRParallel N).initM
          (protocolASRParallel N).initB))
    have hψfin : ∀ (qA : QReg N) (pA : Bool) (m : ASRMsgParallel N) (b : ASRBParallel N),
        ψfin.ofLp ((qA, pA), m, b) =
        if m = (fun _ => (false, false), S0,
            (fun k => b.2.1 (testedIndex S0 k), fun r => b.2.2.1 (untestedIndex S0 r))) ∧
           b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = S0 ∧
           pA = b.2.2.1 j0 then
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * (prodKet (fun i => asrPsi (b.2.1 i))).ofLp qA
        else 0 := by
      intro qA pA ⟨qM, S_msg, xSM, pM⟩ ⟨qB, xB, pB, SB⟩
      dsimp only [ψfin]
      change (runRounds 3 uA'
          (fun r => if r = 0 then permUnitary (asrParallelBobEquiv0 N)
            else if r = 1 then permUnitary (asrParallelBobEquiv1 N) else 1)
          (prodState initA'
            (prodState (basisKet (defaultASRMsgParallel N)) (asrParallelInitB N)))).ofLp
          ((qA, pA), (qM, S_msg, xSM, pM), (qB, xB, pB, SB)) = _
      rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
      have h20 : (Fin.last 2 : Fin 3) ≠ 0 := by decide
      have h21 : (Fin.last 2 : Fin 3) ≠ 1 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
      have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
      have huA0 : uA' 0 = 1 := by simp [uA']
      have huA1 : uA' 1 = permUnitary swapQ := by simp [uA', h10]
      have huA2 : uA' (Fin.last 2) = permUnitary copyP := by simp [uA']
      simp only [h11, h00, h20, h21, h10, huA0, huA1, huA2, ↓reduceIte, liftA_one, liftB_one,
        applyMat_one]
      rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
        applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
      simp only [copyP, asrParallelBobEquiv1_symm_apply, swapQ, asrParallelBobEquiv0_symm_apply,
        Equiv.coe_fn_symm_mk, prodState_apply, initA', basisKet_apply,
        defaultASRMsgParallel_eq, asrParallelInitB_apply, prodKet_apply]
      have hsw : Equiv.swap (defaultTestSubset N) S_msg SB = defaultTestSubset N ↔ SB = S_msg := by
        constructor
        · intro h; have := congrArg (Equiv.swap (defaultTestSubset N) S_msg) h; simpa using this
        · intro h; subst h; simp
      have hx_bool : ∀ a b : Bool, xor a b = false ↔ a = b := fun a b => by
        cases a <;> cases b <;> decide
      have hx_eq : ∀ a b : UntestedIdx N → Bool, xorUntested a b = (fun _ => false) ↔ a = b := by
        intro a b; constructor
        · intro h; funext r; exact (hx_bool _ _).mp (congrFun h r)
        · intro h; subst h; funext r; simp [xorUntested_apply]
      have hx_test : ∀ a b : TestAnn N, xorTestAnn a b = (fun _ => (false, false)) ↔ a = b := by
        intro a b; constructor
        · intro h; funext k; have hk := congrFun h k
          simp only [xorTestAnn_apply, Prod.mk.injEq, hx_bool] at hk; exact Prod.ext hk.1 hk.2
        · intro h; subst h; funext k; simp [xorTestAnn_apply]
      by_cases hcond : (qM, S_msg, xSM, pM) =
          (fun _ => (false, false), S0,
            (fun k => xB (testedIndex S0 k), fun r => pB (untestedIndex S0 r))) ∧
          qB = (fun _ => (false, false)) ∧ SB = S0 ∧ pA = pB j0
      · rcases hcond with ⟨hm, hqB, hSB, hpA⟩
        rcases Prod.mk.inj hm with ⟨hqM, hm1⟩
        rcases Prod.mk.inj hm1 with ⟨hS, hm2⟩
        rcases Prod.mk.inj hm2 with ⟨hxSM, hpM⟩
        subst hqM hS hxSM hpM hqB hSB hpA
        simp only [S0, j0, Bool.xor_self, Equiv.swap_self, Equiv.refl_apply, ite_true,
          and_self, Prod.mk.injEq, hx_test, hx_eq]
        ring
      · simp only [hcond, ↓reduceIte]
        by_cases hA : qM = (fun _ => (false, false)) ∧
            xor pA (pM r₀) = false ∧
            qB = (fun _ => (false, false)) ∧
            S_msg = defaultTestSubset N ∧
            xorTestAnn xSM (fun k => xB (testedIndex S_msg k)) = (fun _ => (false, false)) ∧
            xorUntested pM (fun r => pB (untestedIndex S_msg r)) = (fun _ => false) ∧
            Equiv.swap (defaultTestSubset N) S_msg SB = defaultTestSubset N
        · exfalso
          rcases hA with ⟨hqM, hpA, hqB, hS, hx1, hp1, hSB⟩
          have hS' : S_msg = S0 := hS
          have hxSM : xSM = fun k => xB (testedIndex S0 k) := hS' ▸ (hx_test _ _).mp hx1
          have hpM : pM = fun r => pB (untestedIndex S0 r) := hS' ▸ (hx_eq _ _).mp hp1
          have hSB' : SB = S0 := hS' ▸ hsw.mp hSB
          have hpA' : pA = pM r₀ := (hx_bool _ _).mp hpA
          have hpM0 : pM r₀ = pB j0 := by rw [hpM]
          exact hcond ⟨Prod.ext hqM (Prod.ext hS' (Prod.ext hxSM hpM)),
            hqB, hSB', hpA'.trans hpM0⟩
        · simp only [Prod.mk.injEq, hsw]
          by_cases h1 : qB = (fun _ => (false, false))
          · by_cases h2 : S_msg = defaultTestSubset N
            · by_cases h3 : xorTestAnn xSM (fun k => xB (testedIndex S_msg k)) =
                  (fun _ => (false, false))
              · by_cases h4 : xorUntested pM (fun r => pB (untestedIndex S_msg r)) =
                    (fun _ => false)
                · by_cases h5 : qM = (fun _ => (false, false))
                  · by_cases h6 : xor pA (pM r₀) = false
                    · by_cases h7 : SB = S_msg
                      · exact absurd ⟨h5, h6, h1, h2, h3, h4, by simp [h7]⟩ hA
                      · simp [h7]
                    · simp [h6]
                  · simp [h5]
                · simp [h4]
              · simp [h3]
            · simp [h2]
          · simp [h1]
    have hprob_eval : asrParallelAliceSuccessProb N r₀ S =
        ((8 : ℝ) ^ N)⁻¹ * ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
            (qEff (p j0) (selectBit (x j0) (p j0)) *ᵥ
              (prodKet (fun i => asrPsi (x i))).ofLp)).re := by
      rw [asrParallelAliceSuccessProb_eq]
      have hitem : ∀ y : UntestedIdx N → Bool,
          (protocolASRParallel N).aliceCheatProb S (y r₀) y =
          (((measA'.effect (y r₀) ⊗ₖ
            ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
              (asrParallelMeasB N).effect y)) * pureState ψfin).trace).re := by
        intro y
        have h1 := TwoPartyProtocol.aliceCheatProb_ofFintype (protocolASRParallel N) A' initA'
          hinitA' uA' huA' measA' (y r₀) y
        rw [show S = CheatingAlice.ofFintype (protocolASRParallel N) A' initA' hinitA'
          uA' huA' measA' from rfl, h1, jointProb_eq_densityProb, POVM.densityProb,
          jointPOVM_effect]
        rfl
      simp_rw [hitem, trace_mul_pureState]
      have hterm : ∀ (y : UntestedIdx N → Bool) (a₁ : A') (m₁ : ASRMsgParallel N)
          (b₁ : ASRBParallel N),
          (star (ψfin.ofLp (a₁, m₁, b₁)) *
            ∑ x₂ : A' × ASRMsgParallel N × ASRBParallel N,
              ((measA'.effect (y r₀) a₁ x₂.1 * ((if m₁ = x₂.2.1 then (1 : ℂ) else 0) *
                (asrParallelMeasB N).effect y b₁ x₂.2.2)) * ψfin.ofLp x₂)).re =
          if m₁ = (fun _ => (false, false), S0,
              (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
             b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ a₁.2 = b₁.2.2.1 j0 ∧
             y = (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
               (b₁.2.2.1 (untestedIndex S0 r))) then
            ((8 : ℝ) ^ N)⁻¹ *
              (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1) *
                ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                  (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) a₁.1 q₂ *
                  (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂).re
          else 0 := by
        intro y ⟨qA, pA⟩ m₁ b₁
        have hmB_def : ∀ b₁ b₂ : ASRBParallel N,
            (asrParallelMeasB N).effect y b₁ b₂ =
              if b₁ = b₂ ∧ (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                  (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) = y then 1 else 0 := fun b₁ b₂ => by
          rw [asrParallelMeasB_eq]
          exact @povm_basis_map_effect (ASRBParallel N) (UntestedIdx N → Bool) _ (Classical.decEq _)
            _ _ _ y b₁ b₂
        have hmb : ∀ a₂ : A',
            (∑ mb₂ : ASRMsgParallel N × ASRBParallel N,
              ((measA'.effect (y r₀) (qA, pA) a₂ *
                ((if m₁ = mb₂.1 then (1 : ℂ) else 0) *
                  (asrParallelMeasB N).effect y b₁ mb₂.2)) * ψfin.ofLp (a₂, mb₂))) =
            if y = (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) then
              measA'.effect (y r₀) (qA, pA) a₂ * ψfin.ofLp (a₂, m₁, b₁)
            else 0 := by
          intro a₂
          rw [Fintype.sum_prod_type, Finset.sum_eq_single m₁]
          · rw [Finset.sum_eq_single b₁]
            · rw [hmB_def b₁ b₁]
              by_cases hy : (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                  (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) = y
              · subst hy; simp
              · have hy' : y ≠ (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                    (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) := Ne.symm hy
                simp [hy, hy']
            · intro b₂ _ hne
              rw [hmB_def b₁ b₂]
              simp [hne.symm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro m₂ _ hne
            refine Finset.sum_eq_zero fun b₂ _ => by simp [hne.symm]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Fintype.sum_prod_type]
        simp_rw [hmb]
        rw [hψfin qA pA m₁ b₁]
        by_cases hc :
            m₁ = (fun _ => (false, false), S0,
              (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
            b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ pA = b₁.2.2.1 j0
        · simp only [eq_true hc, ↓reduceIte]
          have hS0 : b₁.2.2.2 = S0 := hc.2.2.1
          by_cases hy : y = (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
              (b₁.2.2.1 (untestedIndex S0 r)))
          · have hcall :
                m₁ = (fun _ => (false, false), S0,
                  (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
                b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ pA = b₁.2.2.1 j0 ∧
                y = (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
                  (b₁.2.2.1 (untestedIndex S0 r))) :=
              ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hy⟩
            simp only [eq_true hcall, ↓reduceIte]
            have hsum_a2 :
                (∑ a₂ : A', if y = (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                    (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) then
                  measA'.effect (y r₀) (qA, pA) a₂ * ψfin.ofLp (a₂, m₁, b₁) else 0) =
                ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                  ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                    (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ *
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂ := by
              rw [hS0]
              simp only [eq_true hy, ↓reduceIte]
              rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single pA,
                Finset.mul_sum]
              · refine Finset.sum_congr rfl fun q₂ _ => ?_
                rw [hψfin q₂ pA m₁ b₁]
                simp only [eq_true hc, ↓reduceIte]
                have hyr : y r₀ = selectBit (b₁.2.1 j0) (b₁.2.2.1 j0) := by rw [hy]
                have hmA : measA'.effect (y r₀) (qA, pA) (q₂, pA) =
                    qEff (b₁.2.2.1 j0) (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ := by
                  simp [measA', hyr, hc.2.2.2]
                rw [hmA]; ring
              · intro p₂ _ hne
                refine Finset.sum_eq_zero fun q₂ _ => ?_
                have hmA0 : measA'.effect (y r₀) (qA, pA) (q₂, p₂) = 0 := by
                  simp [measA', Ne.symm hne]
                simp [hmA0]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hsum_a2]
            have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
            have hc8 : star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ = (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
              rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
                Real.mul_self_sqrt (le_of_lt h8pos)]
            have hprod_eq :
                star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp qA) *
                  (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                    ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                      (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂) =
                (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
                  (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp qA) *
                    ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                      (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂) := by
              rw [star_mul']
              calc (star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                      star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp qA)) *
                    (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                      ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                        (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ *
                        (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂)
                  = (star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                    (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp qA) *
                      ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                        (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ *
                        (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂) := by ring
                _ = _ := by rw [hc8]
            rw [hprod_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
          · rw [hS0]
            simp only [eq_false hy, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero,
              Complex.zero_re]
        · have hnot : ¬ (m₁ = (fun _ => (false, false), S0,
                (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
              b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ pA = b₁.2.2.1 j0 ∧
              y = (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
                (b₁.2.2.1 (untestedIndex S0 r)))) := fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          simp only [eq_false hc, eq_false hnot, ↓reduceIte, star_zero, zero_mul, Complex.zero_re]
      have hre_sum : ∀ y : UntestedIdx N → Bool,
          (star ψfin.ofLp ⬝ᵥ
            (((measA'.effect (y r₀) ⊗ₖ
              ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
                (asrParallelMeasB N).effect y)) *ᵥ ψfin.ofLp))).re =
          ∑ a₁ : A', ∑ m₁ : ASRMsgParallel N, ∑ b₁ : ASRBParallel N,
            (star (ψfin.ofLp (a₁, m₁, b₁)) *
              ∑ x₂ : A' × ASRMsgParallel N × ASRBParallel N,
                ((measA'.effect (y r₀) a₁ x₂.1 * ((if m₁ = x₂.2.1 then (1 : ℂ) else 0) *
                  (asrParallelMeasB N).effect y b₁ x₂.2.2)) * ψfin.ofLp x₂)).re := by
        intro y
        simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.one_apply, Pi.star_apply]
        rw [Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Complex.re_sum]
      simp_rw [hre_sum, hterm]
      conv_lhs =>
        arg 2; ext y
        arg 2; ext a₁
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext y
        rw [Finset.sum_comm]
      have hcollapse_A : ∀ b₁ : ASRBParallel N,
          (∑ y : UntestedIdx N → Bool, ∑ a₁ : A', ∑ m₁ : ASRMsgParallel N,
            if m₁ = (fun _ => (false, false), S0,
                (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
               b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ a₁.2 = b₁.2.2.1 j0 ∧
               y = (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
                 (b₁.2.2.1 (untestedIndex S0 r))) then
              ((8 : ℝ) ^ N)⁻¹ *
                (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1) *
                  ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                    (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) a₁.1 q₂ *
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂).re
            else 0) =
          if b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 then
            ((8 : ℝ) ^ N)⁻¹ *
              (star (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp ⬝ᵥ
                (qEff (b₁.2.2.1 j0) (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) *ᵥ
                  (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp)).re
          else 0 := by
        intro b₁
        rw [Finset.sum_eq_single (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
            (b₁.2.2.1 (untestedIndex S0 r)))]
        · by_cases hb : b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0
          · have ha : (∑ a₁ : A', ∑ m₁ : ASRMsgParallel N,
                if m₁ = (fun _ => (false, false), S0,
                    (fun k => b₁.2.1 (testedIndex S0 k),
                      fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
                   b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ a₁.2 = b₁.2.2.1 j0 ∧
                   (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
                     (b₁.2.2.1 (untestedIndex S0 r))) =
                   (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
                     (b₁.2.2.1 (untestedIndex S0 r))) then
                  ((8 : ℝ) ^ N)⁻¹ *
                    (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1) *
                      ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                        (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) a₁.1 q₂ *
                        (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂).re
                else 0) =
                ∑ qA : QReg N, ((8 : ℝ) ^ N)⁻¹ *
                  (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp qA) *
                    ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                      (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) qA q₂ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂).re := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun qA _ => ?_
              rw [Finset.sum_eq_single (b₁.2.2.1 j0)]
              · rw [Finset.sum_eq_single (fun _ => (false, false), S0,
                    (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r)))]
                · simp [hb]
                · intro m₁ _ hne; simp [hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro p₂ _ hne
                refine Finset.sum_eq_zero fun m₁ _ => by simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [ha, ← Finset.mul_sum, ← Complex.re_sum]
            simp only [eq_true hb, ↓reduceIte]
            rfl
          · simp only [eq_false hb, ↓reduceIte]
            refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun m₁ _ => ?_
            split_ifs with h
            · exact absurd ⟨h.2.1, h.2.2.1⟩ hb
            · rfl
        · intro y _ hne
          refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun m₁ _ => by simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hreord :
          (∑ y : UntestedIdx N → Bool, ∑ b₁ : ASRBParallel N, ∑ a₁ : A', ∑ m₁ : ASRMsgParallel N,
            if m₁ = (fun _ => (false, false), S0,
                (fun k => b₁.2.1 (testedIndex S0 k), fun r => b₁.2.2.1 (untestedIndex S0 r))) ∧
               b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 ∧ a₁.2 = b₁.2.2.1 j0 ∧
               y = (fun r => selectBit (b₁.2.1 (untestedIndex S0 r))
                 (b₁.2.2.1 (untestedIndex S0 r))) then
              ((8 : ℝ) ^ N)⁻¹ *
                (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1) *
                  ∑ q₂ : QReg N, qEff (b₁.2.2.1 j0)
                    (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) a₁.1 q₂ *
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂).re
            else 0) =
          ∑ b₁ : ASRBParallel N,
            if b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = S0 then
              ((8 : ℝ) ^ N)⁻¹ *
                (star (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp ⬝ᵥ
                  (qEff (b₁.2.2.1 j0) (selectBit (b₁.2.1 j0) (b₁.2.2.1 j0)) *ᵥ
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp)).re
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => hcollapse_A b₁
      rw [hreord]
      let eB : ASRBParallel N ≃
          ((Fin N → Bool × Bool) × (Fin N → Bool) × (QReg N × TestSubset N)) :=
        { toFun := fun ⟨qB, x, p, S_sub⟩ => (x, p, (qB, S_sub))
          invFun := fun ⟨x, p, qB, S_sub⟩ => (qB, x, p, S_sub)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [← Equiv.sum_comp eB.symm, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single ((fun _ => (false, false)), S0)]
      · dsimp only [eB, Equiv.coe_fn_symm_mk]
        simp only [and_self, ↓reduceIte]
      · intro qS _ hne
        have hnot : ¬ (qS.1 = (fun _ => (false, false)) ∧ qS.2 = S0) :=
          fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        dsimp only [eB, Equiv.coe_fn_symm_mk]
        simp only [eq_false hnot, ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    -- Evaluate `hprob_eval` via single-site factorization at `j0`.
    have hdot_qEff : ∀ (x : Fin N → Bool × Bool) (p : Bool) (g : Bool),
        (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
          (qEff p g *ᵥ (prodKet (fun i => asrPsi (x i))).ofLp)).re =
        (star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM p g *ᵥ (asrPsi (x j0)).ofLp)).re := by
      intro x p g
      have hc : (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
            (qEff p g *ᵥ (prodKet (fun i => asrPsi (x i))).ofLp)) =
          star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM p g *ᵥ (asrPsi (x j0)).ofLp) := by
        dsimp only [qEff]
        simp only [dotProduct, mulVec, tensorMat_apply, prodKet_apply, Pi.star_apply]
        have hpull : ∀ q₁ : QReg N,
            star (∏ i : Fin N, (asrPsi (x i)).ofLp (q₁ i)) *
              ∑ q₂ : QReg N, (∏ i : Fin N, (if i = j0 then sitePOVM p g else 1) (q₁ i) (q₂ i)) *
                (∏ i : Fin N, (asrPsi (x i)).ofLp (q₂ i)) =
            ∑ q₂ : QReg N, ∏ i : Fin N,
              star ((asrPsi (x i)).ofLp (q₁ i)) *
                ((if i = j0 then sitePOVM p g else 1) (q₁ i) (q₂ i) *
                  (asrPsi (x i)).ofLp (q₂ i)) := by
          intro q₁; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        simp_rw [hpull]
        let eQ : (QReg N × QReg N) ≃ (Fin N → QubitPair × QubitPair) :=
          { toFun := fun ⟨q₁, q₂⟩ i => (q₁ i, q₂ i)
            invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun f => rfl }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eQ.symm]
        have hrew :
            (∑ f : Fin N → QubitPair × QubitPair, ∏ i : Fin N,
              star ((asrPsi (x i)).ofLp ((eQ.symm f).1 i)) *
                ((if i = j0 then sitePOVM p g else 1) ((eQ.symm f).1 i) ((eQ.symm f).2 i) *
                  (asrPsi (x i)).ofLp ((eQ.symm f).2 i))) =
            ∑ f : Fin N → QubitPair × QubitPair, ∏ i : Fin N,
              star ((asrPsi (x i)).ofLp (f i).1) *
                ((if i = j0 then sitePOVM p g else 1) (f i).1 (f i).2 *
                  (asrPsi (x i)).ofLp (f i).2) := rfl
        rw [hrew, (Fintype.prod_sum (fun i (u : QubitPair × QubitPair) =>
          star ((asrPsi (x i)).ofLp u.1) *
            ((if i = j0 then sitePOVM p g else 1) u.1 u.2 * (asrPsi (x i)).ofLp u.2))).symm,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
        simp only [↓reduceIte]
        have hother : (∏ i ∈ Finset.univ.erase j0, ∑ u : QubitPair × QubitPair,
              star ((asrPsi (x i)).ofLp u.1) *
                ((if i = j0 then sitePOVM p g else 1) u.1 u.2 * (asrPsi (x i)).ofLp u.2)) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
          simp only [hne, ↓reduceIte]
          rw [Fintype.sum_prod_type]
          have h1 : (∑ u₁ : QubitPair, ∑ u₂ : QubitPair,
              star ((asrPsi (x i)).ofLp u₁) *
                ((1 : Matrix QubitPair QubitPair ℂ) u₁ u₂ * (asrPsi (x i)).ofLp u₂)) =
              ∑ u₁ : QubitPair, star ((asrPsi (x i)).ofLp u₁) * (asrPsi (x i)).ofLp u₁ := by
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            rw [Finset.sum_eq_single u₁]
            · simp
            · intro u₂ _ h12; simp [Ne.symm h12]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hnorm1 : ‖asrPsi (x i)‖ ^ 2 = 1 := by rw [norm_asrPsi, one_pow]
          have hC := congrArg Complex.ofReal hnorm1
          rw [EuclideanSpace.norm_sq_eq] at hC; push_cast at hC
          rw [h1]
          convert hC using 1
          refine Finset.sum_congr rfl fun u _ => by rw [Complex.star_def, Complex.conj_mul']
        rw [hother, mul_one, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₁ _ => by rw [Finset.mul_sum]
      rw [hc]
    rw [hprob_eval]
    simp_rw [hdot_qEff]
    let eX := splitFinFun (α := Bool × Bool) j0
    let eP := splitFinFun (α := Bool) j0
    rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
    have hx_split : ∀ xRest : { i : Fin N // i ≠ j0 } → Bool × Bool,
        (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
          (star (asrPsi ((eX.symm (xRest, c)) j0)).ofLp ⬝ᵥ
            (sitePOVM (p j0) (selectBit ((eX.symm (xRest, c)) j0) (p j0)) *ᵥ
              (asrPsi ((eX.symm (xRest, c)) j0)).ofLp)).re) =
        (2 : ℝ) ^ (N - 1) * (2 * (2 + Real.sqrt 2)) := by
      intro xRest
      have hxJ : ∀ c : Bool × Bool, eX.symm (xRest, c) j0 = c := fun c => by
        simp [eX, splitFinFun_symm_apply]
      simp_rw [hxJ]
      have hp_split : ∀ c : Bool × Bool,
          (∑ p : Fin N → Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (sitePOVM (p j0) (selectBit c (p j0)) *ᵥ
              (asrPsi c).ofLp)).re) =
          (2 : ℝ) ^ (N - 1) * ∑ pj : Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (sitePOVM pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re := by
        intro c
        rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
        have hpj : ∀ (pRest : { i : Fin N // i ≠ j0 } → Bool) (pj : Bool),
            eP.symm (pRest, pj) j0 = pj := fun pRest pj => by simp [eP, splitFinFun_symm_apply]
        simp_rw [hpj, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      simp_rw [hp_split, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm, Fintype.sum_bool]
      have htrue := asrAliceOpt_avg_prob true
      have hfalse := asrAliceOpt_avg_prob false
      have hmatch : ∀ p : Bool,
          (∑ c : Bool × Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (sitePOVM p (selectBit c p) *ᵥ (asrPsi c).ofLp)).re) =
          2 + Real.sqrt 2 := fun p => by
        cases p
        · convert hfalse using 2
        · convert htrue using 2
      rw [hmatch false, hmatch true]; ring
    simp_rw [hx_split, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have h8 : (8 : ℝ) ^ N = ((2 * 2) ^ (N - 1) : ℝ) * (2 : ℝ) ^ (N - 1) * 8 := by
      have hN1 : N = (N - 1) + 1 := by
        have hpos : 0 < N := Fin.pos j0
        omega
      calc (8 : ℝ) ^ N = (8 : ℝ) ^ ((N - 1) + 1) := by rw [← hN1]
        _ = (8 : ℝ) ^ (N - 1) * 8 := pow_succ _ _
        _ = ((2 * 2) * 2) ^ (N - 1) * 8 := by norm_num
        _ = ((2 * 2) ^ (N - 1) : ℝ) * (2 : ℝ) ^ (N - 1) * 8 := by rw [mul_pow]
    rw [h8]
    have hpow1 : ((2 : ℝ) * 2) ^ (N - 1) ≠ 0 := by positivity
    have hpow2 : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
    field_simp
    ring
  exact hS_eq ▸ asrParallelAliceSuccessProb_le_cheatingProb N r₀ S

/-- Theorem C.1 (`main.tex:795-814`) for parallel Protocol 4: for every `N : ℕ` and every
produced ROT instance `r : UntestedIdx N`, dishonest Alice's optimal cheating probability is
`(2 + √2)/4`. -/
theorem protocolASRParallel_aliceCheatingProb (N : ℕ) (r : UntestedIdx N) :
    asrParallelAliceCheatingProb N r = (2 + Real.sqrt 2) / 4 :=
  le_antisymm (protocolASRParallel_aliceCheatingProb_le N r)
    (protocolASRParallel_aliceCheatingProb_ge N r)

/-- Theorem C.1 in trigonometric form (`main.tex:503`) for parallel Protocol 4:
`P_A^* = cos²(π/8)` for every `N : ℕ` and every ROT instance `r : UntestedIdx N`. -/
theorem protocolASRParallel_aliceCheatingProb_cos (N : ℕ) (r : UntestedIdx N) :
    asrParallelAliceCheatingProb N r = Real.cos (Real.pi / 8) ^ 2 := by
  rw [protocolASRParallel_aliceCheatingProb N r, cos_sq_pi_div_eight]

end Papers.arxiv_2507_04015

