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

/-!
# Completeness of Parallel Protocol 4 (`main.tex:497`)

Proves the honest final state identity and full completeness for the literal
`N - ⌊√N⌋`-instance parallel formulation `protocolASRParallel N` of Protocol 4:

* `protocolASRParallel_finalState_apply`: closed-form honest final state.
* `protocolASRParallel_complete`: honest completeness for all `N : ℕ` (Alice never aborts and the
  joint outcome distribution equals the `N - ⌊√N⌋`-fold i.i.d. ROT product distribution).
* `protocolASRParallel_marginal_complete`: every instance `r₀ : UntestedIdx N` is marginally a
  complete ROT instance.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Completeness of Parallel Protocol 4 (`main.tex:497`) -/

/-- Closed-form honest final state of parallel Protocol 4. -/
theorem protocolASRParallel_finalState_apply (N : ℕ)
    (a : ASRAParallel N) (m : ASRMsgParallel N) (b : ASRBParallel N) :
    (protocolASRParallel N).finalState.ofLp (a, m, b) =
      if a.2.2 = (fun k => b.2.1 (testedIndex a.2.1 k),
          fun r => b.2.2.1 (untestedIndex a.2.1 r)) ∧
         m = (fun _ => (false, false), a.2.1, (fun _ => (false, false), fun _ => false)) ∧
         b.1 = (fun _ => (false, false)) ∧
         b.2.2.2 = a.2.1 then
        ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
          (prodKet (fun i => asrPsi (b.2.1 i))).ofLp a.1
      else 0 := by
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
  let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
  rw [TwoPartyProtocol.finalState_eq, TwoPartyProtocol.initState_eq]
  change (runRounds 3
      (fun r => if r = 0 then 1 else if r = 1 then permUnitary (asrParallelAliceEquiv1 N)
        else permUnitary (asrParallelAliceEquiv2 N))
      (fun r => if r = 0 then permUnitary (asrParallelBobEquiv0 N)
        else if r = 1 then permUnitary (asrParallelBobEquiv1 N) else 1)
      (prodState (asrParallelInitA N)
        (prodState (basisKet (defaultASRMsgParallel N)) (asrParallelInitB N)))).ofLp (a, m, b) = _
  rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
  have h20 : (Fin.last 2 : Fin 3) ≠ 0 := by decide
  have h21 : (Fin.last 2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
  have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
  simp only [h11, h00, h20, h21, h10, ↓reduceIte, liftB_one, liftA_one, applyMat_one]
  rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
    applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
  rcases a with ⟨qA, SA, xSA, pA⟩
  rcases m with ⟨qM, SM, xSM, pM⟩
  rcases b with ⟨qB, xB, pB, SB⟩
  simp only [asrParallelAliceEquiv2_symm_apply, asrParallelBobEquiv1_symm_apply,
    asrParallelAliceEquiv1_symm_apply, asrParallelBobEquiv0_symm_apply, prodState_apply,
    asrParallelInitA_apply, asrParallelInitB_apply, basisKet_apply, defaultASRMsgParallel_eq,
    prodKet_apply]
  have hbx : ∀ a b : Bool, xor a b = false ↔ a = b := fun a b => by cases a <;> cases b <;> decide
  have hx0 : ∀ a b : TestAnn N, xorTestAnn a b = (fun _ => (false, false)) ↔ a = b := by
    intro a b; constructor
    · intro h; funext k; have hk := congrFun h k
      simp only [xorTestAnn_apply, Prod.mk.injEq, hbx] at hk; exact Prod.ext hk.1 hk.2
    · intro h; subst h; funext k; simp [xorTestAnn_apply]
  have hp0 : ∀ a b : UntestedIdx N → Bool, xorUntested a b = (fun _ => false) ↔ a = b := by
    intro a b; constructor
    · intro h; funext r; exact (hbx _ _).mp (congrFun h r)
    · intro h; subst h; funext r; simp [xorUntested_apply]
  have hsw : ∀ u v : TestSubset N,
      Equiv.swap (defaultTestSubset N) u v = defaultTestSubset N ↔ v = u := by
    intro u v; constructor
    · intro h; have := congrArg (Equiv.swap (defaultTestSubset N) u) h; simpa using this
    · intro h; subst h; simp
  by_cases hcond : (xSA, pA) = (fun k => xB (testedIndex SA k),
        fun r => pB (untestedIndex SA r)) ∧
      (qM, SM, xSM, pM) = ((fun _ => (false, false)), SA,
        (fun _ => (false, false)), fun _ => false) ∧
      qB = (fun _ => (false, false)) ∧ SB = SA
  · rcases hcond with ⟨h1, h2, h3, h4⟩
    rcases Prod.mk.inj h1 with ⟨hx, hp⟩
    rcases Prod.mk.inj h2 with ⟨hqM, h2'⟩
    rcases Prod.mk.inj h2' with ⟨hSM, h2''⟩
    rcases Prod.mk.inj h2'' with ⟨hxSM, hpM⟩
    subst hx hp hqM hSM hxSM hpM h3 h4
    simp only [hx0, hp0, and_self, ite_true, Equiv.swap_apply_right, Prod.mk.injEq]
    ring
  · simp only [hcond, ite_false]
    by_cases hA : qM = (fun _ => (false, false)) ∧
        (xSM, pM) = ((fun _ => (false, false)), fun _ => false)
    · by_cases hM : qB = (fun _ => (false, false)) ∧
          Equiv.swap (defaultTestSubset N) SA SM = defaultTestSubset N ∧
          (xorTestAnn xSA (fun k => xB (testedIndex SM k)),
            xorUntested pA (fun r => pB (untestedIndex SM r))) =
            ((fun _ => (false, false)), fun _ => false)
      · by_cases hB : Equiv.swap (defaultTestSubset N) SM SB = defaultTestSubset N
        · exfalso
          rcases hA with ⟨hqM, hxm⟩
          rcases Prod.mk.inj hxm with ⟨hxSM, hpM⟩
          rcases hM with ⟨hqB, hS1, hxp⟩
          rcases Prod.mk.inj hxp with ⟨hx1, hp1⟩
          have hSM : SM = SA := (hsw SA SM).mp hS1
          have hSB : SB = SM := (hsw SM SB).mp hB
          subst hSM
          exact hcond ⟨Prod.ext ((hx0 _ _).mp hx1) ((hp0 _ _).mp hp1),
            Prod.ext hqM (Prod.ext rfl (Prod.ext hxSM hpM)), hqB, hSB⟩
        · simp [hB]
      · have hM' : ¬ (qB, Equiv.swap (defaultTestSubset N) SA SM,
            xorTestAnn xSA (fun k => xB (testedIndex SM k)),
            xorUntested pA (fun r => pB (untestedIndex SM r))) =
            (fun _ => (false, false), defaultTestSubset N,
              fun _ => (false, false), fun _ => false) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rcases Prod.mk.inj h2 with ⟨h3, h4⟩
          exact hM ⟨h1, h3, h4⟩
        simp [hM']
    · by_cases hqM : qM = (fun _ => (false, false))
      · by_cases hxSM : xSM = (fun _ => (false, false))
        · have hpM : pM ≠ (fun _ => false) := fun hp => hA ⟨hqM, Prod.ext hxSM hp⟩
          simp [hpM]
        · simp [hxSM]
      · simp [hqM]

/-- Honest completeness of parallel Protocol 4 (`main.tex:497`) for every `N : ℕ`:
1. Alice never aborts (`honestProb none y = 0`).
2. For every `g : UntestedIdx N → Option Bool` and `y : UntestedIdx N → Bool`,
   the joint probability equals the `N - ⌊√N⌋`-fold i.i.d. product of honest ROT distributions. -/
theorem protocolASRParallel_complete (N : ℕ) :
    (∀ y : UntestedIdx N → Bool, (protocolASRParallel N).honestProb none y = 0) ∧
    (∀ (g : UntestedIdx N → Option Bool) (y : UntestedIdx N → Bool),
      (protocolASRParallel N).honestProb (some g) y =
        ∏ r : UntestedIdx N, if g r = some (y r) ∨ g r = none then (1 / 4 : ℝ) else 0) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (TestSubset N) : ℝ) := by
    exact_mod_cast card_testSubset_pos N
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
  have hcA : ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt hcard_pos)]
  have hcB : ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = ((8 : ℝ) ^ N : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt h8pos)]
    push_cast; rfl
  have hsite_exp : ∀ (c : Bool × Bool) (p : Bool) (o : Option Bool),
      star (asrPsi c).ofLp ⬝ᵥ (asrSiteEffect p o *ᵥ (asrPsi c).ofLp) =
        if o = some (selectBit c p) ∨ o = none then (2⁻¹ : ℂ) else 0 := by
    intro c p o
    cases o with
    | none =>
      simp only [asrSiteEffect_none, add_mulVec, dotProduct_add,
        asrZXProj_expect_asrPsi, or_true, ↓reduceIte]
      have h1 : xor false (!p) = !p := by simp
      have h2 : xor true p = !p := by cases p <;> rfl
      rw [h1, h2]
      cases selectBit c (!p) <;> norm_num
    | some u =>
      simp only [asrSiteEffect_some, asrZXProj_expect_asrPsi, Option.some.injEq,
        Option.some_ne_none, or_false]
      have hx : xor u (xor u p) = p := by cases u <;> cases p <;> rfl
      rw [hx]
      by_cases hu : u = selectBit c p
      · simp [hu]
      · simp [hu, Ne.symm hu]
  have hdot_tensor : ∀ (M : Fin N → Matrix QubitPair QubitPair ℂ) (x : Fin N → Bool × Bool),
      star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
        (tensorMat M *ᵥ (prodKet (fun i => asrPsi (x i))).ofLp) =
      ∏ i : Fin N, star (asrPsi (x i)).ofLp ⬝ᵥ (M i *ᵥ (asrPsi (x i)).ofLp) := by
    intro M x
    simp only [dotProduct, mulVec, tensorMat_apply, prodKet_apply, Pi.star_apply]
    have hpull : ∀ q₁ : QReg N,
        star (∏ i : Fin N, (asrPsi (x i)).ofLp (q₁ i)) *
          ∑ q₂ : QReg N, (∏ i : Fin N, M i (q₁ i) (q₂ i)) *
            (∏ i : Fin N, (asrPsi (x i)).ofLp (q₂ i)) =
        ∑ q₂ : QReg N, ∏ i : Fin N,
          star ((asrPsi (x i)).ofLp (q₁ i)) * (M i (q₁ i) (q₂ i) * (asrPsi (x i)).ofLp (q₂ i)) := by
      intro q₁
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hpull]
    have hprod_sum2 :
        (∑ q₁ : QReg N, ∑ q₂ : QReg N, ∏ i : Fin N,
          star ((asrPsi (x i)).ofLp (q₁ i)) * (M i (q₁ i) (q₂ i) * (asrPsi (x i)).ofLp (q₂ i))) =
        ∏ i : Fin N, ∑ u₁ : QubitPair, ∑ u₂ : QubitPair,
          star ((asrPsi (x i)).ofLp u₁) * (M i u₁ u₂ * (asrPsi (x i)).ofLp u₂) := by
      let eQ : (QReg N × QReg N) ≃ (Fin N → QubitPair × QubitPair) :=
        { toFun := fun ⟨q₁, q₂⟩ i => (q₁ i, q₂ i)
          invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun f => rfl }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eQ.symm]
      have hrewrite :
          (∑ f : Fin N → QubitPair × QubitPair,
            ∏ i : Fin N, star ((asrPsi (x i)).ofLp ((eQ.symm f).1 i)) *
              (M i ((eQ.symm f).1 i) ((eQ.symm f).2 i) * (asrPsi (x i)).ofLp ((eQ.symm f).2 i))) =
          ∑ f : Fin N → QubitPair × QubitPair,
            ∏ i : Fin N, star ((asrPsi (x i)).ofLp (f i).1) *
              (M i (f i).1 (f i).2 * (asrPsi (x i)).ofLp (f i).2) := rfl
      rw [hrewrite]
      rw [(Fintype.prod_sum (fun i (u : QubitPair × QubitPair) =>
        star ((asrPsi (x i)).ofLp u.1) * (M i u.1 u.2 * (asrPsi (x i)).ofLp u.2))).symm]
      refine Finset.prod_congr rfl fun i _ => Fintype.sum_prod_type _
    rw [hprod_sum2]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun u₁ _ => by rw [Finset.mul_sum]
  have hpsi_one : ∀ c : Bool × Bool,
      star (asrPsi c).ofLp ⬝ᵥ ((1 : Matrix QubitPair QubitPair ℂ) *ᵥ (asrPsi c).ofLp) = 1 := by
    intro c
    rw [Matrix.one_mulVec]
    have hnorm1 : ‖asrPsi c‖ ^ 2 = 1 := by rw [norm_asrPsi, one_pow]
    have h0 := congrArg Complex.ofReal hnorm1
    rw [EuclideanSpace.norm_sq_eq] at h0; push_cast at h0
    convert h0 using 1
    refine Finset.sum_congr rfl fun u _ => by
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj']
  have hpsi_self : ∀ c : Bool × Bool,
      star (asrPsi c).ofLp ⬝ᵥ (pureState (asrPsi c) *ᵥ (asrPsi c).ofLp) = 1 := by
    intro c
    have hC : star (asrPsi c).ofLp ⬝ᵥ (asrPsi c).ofLp = 1 := by
      simpa only [Matrix.one_mulVec] using hpsi_one c
    simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply]
    have hpull : ∀ u : QubitPair,
        star ((asrPsi c).ofLp u) *
          ∑ v : QubitPair, (asrPsi c).ofLp u * star ((asrPsi c).ofLp v) * (asrPsi c).ofLp v =
        (star ((asrPsi c).ofLp u) * (asrPsi c).ofLp u) *
          (star (asrPsi c).ofLp ⬝ᵥ (asrPsi c).ofLp) := by
      intro u
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    simp_rw [hpull, hC, mul_one]
    exact hC
  have hinner : ∀ (oA : Option (UntestedIdx N → Option Bool)) (S : TestSubset N)
      (x : Fin N → Bool × Bool) (p : Fin N → Bool),
      (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
        (asrParallelBranchEffect S (fun k => x (testedIndex S k))
          (fun r => p (untestedIndex S r)) oA *ᵥ
          (prodKet (fun i => asrPsi (x i))).ofLp)) =
      match oA with
      | none => 0
      | some g => ∏ r : UntestedIdx N,
          if g r = some (selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) ∨ g r = none
          then (2⁻¹ : ℂ) else 0 := by
    intro oA S x p
    cases oA with
    | none =>
      rw [asrParallelBranchEffect_none, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
          (prodKet (fun i => asrPsi (x i))).ofLp = 1 := by
        have h1' : star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
            ((tensorMat fun _ => (1 : Matrix QubitPair QubitPair ℂ)) *ᵥ
              (prodKet (fun i => asrPsi (x i))).ofLp) = 1 := by
          rw [hdot_tensor]
          exact Finset.prod_eq_one fun i _ => hpsi_one (x i)
        rwa [tensorMat_one, Matrix.one_mulVec] at h1'
      have h2 : star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
          (asrTestPassProj S (fun k => x (testedIndex S k)) *ᵥ
            (prodKet (fun i => asrPsi (x i))).ofLp) = 1 := by
        rw [asrTestPassProj_eq, hdot_tensor]
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i ∈ S.1
        · simp only [hi, ↓reduceDIte]
          set k := (S.1.orderIsoOfFin S.2).symm ⟨i, hi⟩
          have hk : testedIndex S k = i := by
            change ((S.1.orderIsoOfFin S.2) k).1 = i
            rw [(S.1.orderIsoOfFin S.2).apply_symm_apply]
          rw [hk]
          exact hpsi_self (x i)
        · simp only [hi, ↓reduceDIte]
          exact hpsi_one (x i)
      rw [h1, h2, sub_self]
    | some g =>
      rw [asrParallelBranchEffect_some, asrParallelPassEffect_eq, hdot_tensor, prod_fin_splitTest S]
      rw [Finset.prod_eq_one (fun k _ => by
        rw [splitTestEquiv_symm_tested]; exact hpsi_self (x (testedIndex S k))), one_mul]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [splitTestEquiv_symm_untested]
      exact hsite_exp (x (untestedIndex S r)) (p (untestedIndex S r)) (g r)
  -- Express `(protocolASRParallel N).honestProb oA y` via `protocolASRParallel_finalState_apply`.
  have hprob_eq : ∀ (oA : Option (UntestedIdx N → Option Bool)) (y : UntestedIdx N → Bool),
      (protocolASRParallel N).honestProb oA y =
        ((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹) *
          ∑ S : TestSubset N, ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y then
              (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
                (asrParallelBranchEffect S (fun k => x (testedIndex S k))
                  (fun r => p (untestedIndex S r)) oA *ᵥ
                  (prodKet (fun i => asrPsi (x i))).ofLp)).re
            else 0 := by
    intro oA y
    let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
    let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
    let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
    let ψfin : EuclideanSpace ℂ (ASRAParallel N × (ASRMsgParallel N × ASRBParallel N)) :=
      (protocolASRParallel N).finalState
    rw [TwoPartyProtocol.honestProb_eq]
    change jointProb (asrParallelMeasA N) (asrParallelMeasB N) ψfin oA y = _
    rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect, trace_mul_pureState]
    dsimp only
    have hsum_full :
        (star ψfin.ofLp ⬝ᵥ
          (((asrParallelMeasA N).effect oA ⊗ₖ
            ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
              (asrParallelMeasB N).effect y)) *ᵥ ψfin.ofLp)) =
        ∑ S : TestSubset N, ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y then
            (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
              (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
                (asrParallelBranchEffect S (fun k => x (testedIndex S k))
                  (fun r => p (untestedIndex S r)) oA *ᵥ
                  (prodKet (fun i => asrPsi (x i))).ofLp))
          else 0 := by
      simp only [dotProduct, mulVec, Pi.star_apply, kroneckerMap_apply, Matrix.one_apply]
      have hmA_def : ∀ a₁ a₂ : ASRAParallel N,
          (asrParallelMeasA N).effect oA a₁ a₂ =
            if a₁.2 = a₂.2 then
              asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1
            else 0 := fun a₁ a₂ => by
        rw [asrParallelMeasA_effect_apply]
        split_ifs <;> simp_all
      have hmB_def : ∀ b₁ b₂ : ASRBParallel N,
          (asrParallelMeasB N).effect y b₁ b₂ =
            if b₁ = b₂ ∧
                (fun r => selectBit (b₁.2.1 (untestedIndex b₁.2.2.2 r))
                  (b₁.2.2.1 (untestedIndex b₁.2.2.2 r))) = y then
              1 else 0 := by
        intro b₁ b₂
        rw [asrParallelMeasB_eq]
        exact @povm_basis_map_effect (ASRBParallel N) (UntestedIdx N → Bool) _ (Classical.decEq _)
          _ _ _ y b₁ b₂
      have hterm1 : ∀ a₁ : ASRAParallel N, ∀ m₁ : ASRMsgParallel N, ∀ b₁ : ASRBParallel N,
          star (ψfin.ofLp (a₁, m₁, b₁)) *
            (∑ x₂ : ASRAParallel N × ASRMsgParallel N × ASRBParallel N,
              ((asrParallelMeasA N).effect oA a₁ x₂.1 *
                ((if m₁ = x₂.2.1 then (1 : ℂ) else 0) *
                  (asrParallelMeasB N).effect y b₁ x₂.2.2)) * ψfin.ofLp x₂) =
          if a₁.2.2 = (fun k => b₁.2.1 (testedIndex a₁.2.1 k),
              fun r => b₁.2.2.1 (untestedIndex a₁.2.1 r)) ∧
             m₁ = (fun _ => (false, false), a₁.2.1,
              (fun _ => (false, false), fun _ => false)) ∧
             b₁.1 = (fun _ => (false, false)) ∧
             b₁.2.2.2 = a₁.2.1 ∧
             (fun r => selectBit (b₁.2.1 (untestedIndex a₁.2.1 r))
               (b₁.2.2.1 (untestedIndex a₁.2.1 r))) = y then
            (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
              (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1) *
                ∑ q₂ : QReg N,
                  asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂)
          else 0 := by
        intro a₁ m₁ b₁
        have hψ1 : ψfin.ofLp (a₁, m₁, b₁) =
            (protocolASRParallel N).finalState.ofLp (a₁, m₁, b₁) := rfl
        rw [hψ1, protocolASRParallel_finalState_apply]
        by_cases hcond1 :
            a₁.2.2 = (fun k => b₁.2.1 (testedIndex a₁.2.1 k),
                fun r => b₁.2.2.1 (untestedIndex a₁.2.1 r)) ∧
              m₁ = (fun _ => (false, false), a₁.2.1,
                (fun _ => (false, false), fun _ => false)) ∧
              b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = a₁.2.1
        · have hsub : b₁.2.2.2 = a₁.2.1 := hcond1.2.2.2
          by_cases hy : (fun r => selectBit (b₁.2.1 (untestedIndex a₁.2.1 r))
              (b₁.2.2.1 (untestedIndex a₁.2.1 r))) = y
          · have hsum_a2 :
                (∑ a₂ : ASRAParallel N, ∑ mb₂ : ASRMsgParallel N × ASRBParallel N,
                  ((asrParallelMeasA N).effect oA a₁ a₂ *
                    ((if m₁ = mb₂.1 then (1 : ℂ) else 0) *
                      (asrParallelMeasB N).effect y b₁ mb₂.2)) * ψfin.ofLp (a₂, mb₂)) =
                ∑ q₂ : QReg N,
                  asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                    (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂) := by
              have hmb : ∀ a₂ : ASRAParallel N,
                  (∑ mb₂ : ASRMsgParallel N × ASRBParallel N,
                    ((asrParallelMeasA N).effect oA a₁ a₂ *
                      ((if m₁ = mb₂.1 then (1 : ℂ) else 0) *
                        (asrParallelMeasB N).effect y b₁ mb₂.2)) * ψfin.ofLp (a₂, mb₂)) =
                  (asrParallelMeasA N).effect oA a₁ a₂ * ψfin.ofLp (a₂, m₁, b₁) := by
                intro a₂
                rw [Fintype.sum_prod_type, Finset.sum_eq_single m₁]
                · rw [Finset.sum_eq_single b₁]
                  · simp [hmB_def, hsub, hy]
                  · intro b₂ _ hne
                    have : (asrParallelMeasB N).effect y b₁ b₂ = 0 := by
                      rw [hmB_def]; simp [Ne.symm hne]
                    simp [this]
                  · intro hm; exact absurd (Finset.mem_univ _) hm
                · intro m₂ _ hne
                  refine Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              simp_rw [hmb]
              let eA : ASRAParallel N ≃
                  (QReg N × (TestSubset N × (TestAnn N × (UntestedIdx N → Bool)))) :=
                { toFun := fun a => (a.1, a.2)
                  invFun := fun p => (p.1, p.2)
                  left_inv := fun ⟨_, _, _⟩ => rfl
                  right_inv := fun ⟨_, _, _⟩ => rfl }
              rw [← Equiv.sum_comp eA.symm, Fintype.sum_prod_type]
              dsimp only [eA, Equiv.coe_fn_symm_mk]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              rw [Finset.sum_eq_single a₁.2]
              · have hmA_ok : (asrParallelMeasA N).effect oA a₁ (q₂, a₁.2) =
                    asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ := by
                  rw [hmA_def]; simp
                have hψ2 : ψfin.ofLp ((q₂, a₁.2), m₁, b₁) =
                    ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂ := by
                  change (protocolASRParallel N).finalState.ofLp ((q₂, a₁.2), m₁, b₁) = _
                  rw [protocolASRParallel_finalState_apply]
                  dsimp only
                  simp only [hcond1, and_self, ↓reduceIte]
                rw [hmA_ok, hψ2]
              · intro c₂ _ hne
                have hmA0 : (asrParallelMeasA N).effect oA a₁ (q₂, c₂) = 0 := by
                  rw [hmA_def]; simp [Ne.symm hne]
                rw [hmA0, zero_mul]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            have hpullC :
                (∑ q₂ : QReg N,
                  asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                    (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂)) =
                ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                  ∑ q₂ : QReg N, asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                    (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => by ring
            rw [Fintype.sum_prod_type]
            dsimp only
            rw [hsum_a2, hpullC]
            have hcond_full :
                a₁.2.2 = (fun k => b₁.2.1 (testedIndex a₁.2.1 k),
                    fun r => b₁.2.2.1 (untestedIndex a₁.2.1 r)) ∧
                  m₁ = (fun _ => (false, false), a₁.2.1,
                    (fun _ => (false, false), fun _ => false)) ∧
                  b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = a₁.2.1 ∧
                  (fun r => selectBit (b₁.2.1 (untestedIndex a₁.2.1 r))
                    (b₁.2.2.1 (untestedIndex a₁.2.1 r))) = y :=
              ⟨hcond1.1, hcond1.2.1, hcond1.2.2.1, hcond1.2.2.2, hy⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond1),
              ite_eq_left_of_eq_true _ _ (eq_true hcond_full), star_mul', star_mul']
            have hcomb :
                (star ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                  star ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) =
                (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) := by
              calc (star ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      star ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                    (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)
                  = (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      star ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) *
                    (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                      star ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) := by ring
                _ = ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ * ((8 : ℝ) ^ N : ℂ)⁻¹ := by
                    rw [hcA, hcB]
                _ = _ := by push_cast; rfl
            calc (star ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                    star ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                    star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1)) *
                  (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                    ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                    ∑ q₂ : QReg N, asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂)
                = ((star ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      star ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                    (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)) *
                  (star ((prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp a₁.1) *
                    ∑ q₂ : QReg N, asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                      (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂) := by ring
              _ = _ := by rw [hcomb]
          · simp only [hcond1, and_self, true_and, eq_false hy, ↓reduceIte]
            rw [Fintype.sum_prod_type]
            refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a₂ _ => ?_)
            rw [Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun m₂ _ => Finset.sum_eq_zero fun b₂ _ => ?_
            have hb0 : (asrParallelMeasB N).effect y b₁ b₂ = 0 := by
              rw [hmB_def]
              by_cases h12 : b₁ = b₂
              · subst h12; simp [hsub, hy]
              · simp [h12]
            simp [hb0]
        · simp only [eq_false hcond1, ↓reduceIte]
          have hnot : ¬ (a₁.2.2 = (fun k => b₁.2.1 (testedIndex a₁.2.1 k),
                fun r => b₁.2.2.1 (untestedIndex a₁.2.1 r)) ∧
              m₁ = (fun _ => (false, false), a₁.2.1,
                (fun _ => (false, false), fun _ => false)) ∧
              b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = a₁.2.1 ∧
              (fun r => selectBit (b₁.2.1 (untestedIndex a₁.2.1 r))
                (b₁.2.2.1 (untestedIndex a₁.2.1 r))) = y) :=
            fun h => hcond1 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
          simp only [eq_false hnot, ↓reduceIte]; simp
      conv_lhs =>
        rw [Fintype.sum_prod_type]
        arg 2; ext a₁
        rw [Fintype.sum_prod_type]
        arg 2; ext m₁
        arg 2; ext b₁
        rw [hterm1 a₁ m₁ b₁]
      let eAll : (ASRAParallel N × ASRMsgParallel N × ASRBParallel N) ≃
          ((TestSubset N × (Fin N → Bool × Bool) × (Fin N → Bool)) ×
            (QReg N × (TestAnn N × (UntestedIdx N → Bool)) × ASRMsgParallel N ×
              (QReg N × TestSubset N))) :=
        { toFun := fun ⟨⟨qA, SA, xpA⟩, m, ⟨qB, x, p, SB⟩⟩ =>
            ((SA, x, p), (qA, xpA, m, (qB, SB)))
          invFun := fun ⟨⟨SA, x, p⟩, ⟨qA, xpA, m, qB, SB⟩⟩ =>
            ((qA, SA, xpA), m, (qB, x, p, SB))
          left_inv := fun ⟨⟨_, _, _⟩, _, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _, _⟩⟩ => rfl }
      have hprod_id :
          (∑ a₁ : ASRAParallel N, ∑ m₁ : ASRMsgParallel N, ∑ b₁ : ASRBParallel N,
            if a₁.2.2 = (fun k => b₁.2.1 (testedIndex a₁.2.1 k),
                  fun r => b₁.2.2.1 (untestedIndex a₁.2.1 r)) ∧
               m₁ = (fun _ => (false, false), a₁.2.1,
                  (fun _ => (false, false), fun _ => false)) ∧
               b₁.1 = (fun _ => (false, false)) ∧
               b₁.2.2.2 = a₁.2.1 ∧
               (fun r => selectBit (b₁.2.1 (untestedIndex a₁.2.1 r))
                  (b₁.2.2.1 (untestedIndex a₁.2.1 r))) = y then
              (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
                (star ((prodKet fun i => asrPsi (b₁.2.1 i)).ofLp a₁.1) *
                  ∑ q₂ : QReg N,
                    asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 q₂ *
                      (prodKet fun i => asrPsi (b₁.2.1 i)).ofLp q₂)
            else 0) =
          ∑ x : ASRAParallel N × ASRMsgParallel N × ASRBParallel N,
            if x.1.2.2 = (fun k => x.2.2.2.1 (testedIndex x.1.2.1 k),
                  fun r => x.2.2.2.2.1 (untestedIndex x.1.2.1 r)) ∧
               x.2.1 = (fun _ => (false, false), x.1.2.1,
                  (fun _ => (false, false), fun _ => false)) ∧
               x.2.2.1 = (fun _ => (false, false)) ∧
               x.2.2.2.2.2 = x.1.2.1 ∧
               (fun r => selectBit (x.2.2.2.1 (untestedIndex x.1.2.1 r))
                  (x.2.2.2.2.1 (untestedIndex x.1.2.1 r))) = y then
              (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
                (star ((prodKet fun i => asrPsi (x.2.2.2.1 i)).ofLp x.1.1) *
                  ∑ q₂ : QReg N,
                    asrParallelBranchEffect x.1.2.1 x.1.2.2.1 x.1.2.2.2 oA x.1.1 q₂ *
                      (prodKet fun i => asrPsi (x.2.2.2.1 i)).ofLp q₂)
            else 0 := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hprod_id, ← Equiv.sum_comp eAll.symm]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type]
      dsimp only [eAll, Equiv.coe_fn_symm_mk]
      by_cases hy : (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y
      · simp only [hy, ↓reduceIte]
        have hqA_sum :
            (∑ qA : QReg N, ∑ rem : (TestAnn N × (UntestedIdx N → Bool)) × ASRMsgParallel N ×
                (QReg N × TestSubset N),
              if rem.1 = (fun k => x (testedIndex S k), fun r => p (untestedIndex S r)) ∧
                 rem.2.1 = (fun _ => (false, false), S,
                    (fun _ => (false, false), fun _ => false)) ∧
                 rem.2.2.1 = (fun _ => (false, false)) ∧
                 rem.2.2.2 = S ∧
                 (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y then
                (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
                  (star ((prodKet (fun i => asrPsi (x i))).ofLp qA) *
                    ∑ q₂ : QReg N,
                      asrParallelBranchEffect S rem.1.1 rem.1.2 oA qA q₂ *
                        (prodKet (fun i => asrPsi (x i))).ofLp q₂)
              else 0) =
            ∑ qA : QReg N,
              (((Fintype.card (TestSubset N) : ℝ)⁻¹ * ((8 : ℝ) ^ N)⁻¹ : ℝ) : ℂ) *
                (star ((prodKet (fun i => asrPsi (x i))).ofLp qA) *
                  ∑ q₂ : QReg N,
                    asrParallelBranchEffect S (fun k => x (testedIndex S k))
                      (fun r => p (untestedIndex S r)) oA qA q₂ *
                      (prodKet (fun i => asrPsi (x i))).ofLp q₂) := by
          refine Finset.sum_congr rfl fun qA _ => ?_
          rw [Finset.sum_eq_single
            ((fun k => x (testedIndex S k), fun r => p (untestedIndex S r)),
              (fun _ => (false, false), S, (fun _ => (false, false), fun _ => false)),
              (fun _ => (false, false)), S)]
          · simp [hy]
          · intro rem _ hne
            have hnot : ¬ (rem.1 = (fun k => x (testedIndex S k),
                  fun r => p (untestedIndex S r)) ∧
                rem.2.1 = (fun _ => (false, false), S,
                  (fun _ => (false, false), fun _ => false)) ∧
                rem.2.2.1 = (fun _ => (false, false)) ∧
                rem.2.2.2 = S ∧
                (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y) := by
              intro h
              exact hne (Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2.1)))
            simp only [hnot, ↓reduceIte]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp only [hy] at hqA_sum
        rw [hqA_sum, ← Finset.mul_sum]
      · simp only [eq_false hy, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum_full]
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · exact Complex.re_ofReal_mul _ _
    · simp
  constructor
  · intro y
    rw [hprob_eq]
    have hz : ∀ (S : TestSubset N) (x : Fin N → Bool × Bool) (p : Fin N → Bool),
        (if (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y then
          (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
            (asrParallelBranchEffect S (fun k => x (testedIndex S k))
              (fun r => p (untestedIndex S r)) none *ᵥ
              (prodKet (fun i => asrPsi (x i))).ofLp)).re
        else 0) = 0 := by
      intro S x p
      rw [hinner]
      simp
    simp_rw [hz, Finset.sum_const_zero, mul_zero]
  · intro g y
    rw [hprob_eq]
    have hre_inner : ∀ (S : TestSubset N) (x : Fin N → Bool × Bool) (p : Fin N → Bool),
        (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
          (asrParallelBranchEffect S (fun k => x (testedIndex S k))
            (fun r => p (untestedIndex S r)) (some g) *ᵥ
            (prodKet (fun i => asrPsi (x i))).ofLp)).re =
        ∏ r : UntestedIdx N,
          if g r = some (selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) ∨ g r = none
          then (1 / 2 : ℝ) else 0 := by
      intro S x p
      rw [hinner]
      dsimp only
      have hcast :
          (∏ r : UntestedIdx N,
            if g r = some (selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) ∨ g r = none
            then (2⁻¹ : ℂ) else 0) =
          ((∏ r : UntestedIdx N,
            if g r = some (selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) ∨ g r = none
            then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) := by
        push_cast
        refine Finset.prod_congr rfl fun r _ => ?_
        split_ifs <;> norm_num
      rw [hcast, Complex.ofReal_re]
    have hsum_S : ∀ S : TestSubset N,
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if (fun r => selectBit (x (untestedIndex S r)) (p (untestedIndex S r))) = y then
            (star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
              (asrParallelBranchEffect S (fun k => x (testedIndex S k))
                (fun r => p (untestedIndex S r)) (some g) *ᵥ
                (prodKet (fun i => asrPsi (x i))).ofLp)).re
          else 0) =
        (8 : ℝ) ^ N *
          ∏ r : UntestedIdx N, if g r = some (y r) ∨ g r = none then (1 / 4 : ℝ) else 0 := by
      intro S
      simp_rw [hre_inner]
      let eXP : ((Fin N → Bool × Bool) × (Fin N → Bool)) ≃
          ((Fin (Nat.sqrt N) → (Bool × Bool) × Bool) ×
            (UntestedIdx N → (Bool × Bool) × Bool)) :=
        { toFun := fun ⟨x, p⟩ =>
            (fun k => (x (testedIndex S k), p (testedIndex S k)),
             fun r => (x (untestedIndex S r), p (untestedIndex S r)))
          invFun := fun ⟨fS, fC⟩ =>
            (fun i => match (splitTestEquiv S).symm i with
              | Sum.inl k => (fS k).1 | Sum.inr r => (fC r).1,
             fun i => match (splitTestEquiv S).symm i with
              | Sum.inl k => (fS k).2 | Sum.inr r => (fC r).2)
          left_inv := fun ⟨x, p⟩ => by
            refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
            · cases h : (splitTestEquiv S).symm i with
              | inl k =>
                have hi : i = testedIndex S k := (splitTestEquiv S).symm_apply_eq.mp h
                simp [h, ← hi]
              | inr r =>
                have hi : i = untestedIndex S r := (splitTestEquiv S).symm_apply_eq.mp h
                simp [h, ← hi]
            · cases h : (splitTestEquiv S).symm i with
              | inl k =>
                have hi : i = testedIndex S k := (splitTestEquiv S).symm_apply_eq.mp h
                simp [h, ← hi]
              | inr r =>
                have hi : i = untestedIndex S r := (splitTestEquiv S).symm_apply_eq.mp h
                simp [h, ← hi]
          right_inv := fun ⟨fS, fC⟩ => by
            ext k <;> simp [splitTestEquiv_symm_tested, splitTestEquiv_symm_untested] }
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eXP.symm, Fintype.sum_prod_type]
      have hfactor : ∀ (fS : Fin (Nat.sqrt N) → (Bool × Bool) × Bool)
          (fC : UntestedIdx N → (Bool × Bool) × Bool),
          (if (fun r => selectBit ((eXP.symm (fS, fC)).1 (untestedIndex S r))
              ((eXP.symm (fS, fC)).2 (untestedIndex S r))) = y then
            ∏ r : UntestedIdx N,
              if g r = some (selectBit ((eXP.symm (fS, fC)).1 (untestedIndex S r))
                  ((eXP.symm (fS, fC)).2 (untestedIndex S r))) ∨ g r = none
              then (1 / 2 : ℝ) else 0
          else 0) =
          ∏ r : UntestedIdx N,
            if selectBit (fC r).1 (fC r).2 = y r then
              (if g r = some (y r) ∨ g r = none then (1 / 2 : ℝ) else 0)
            else 0 := by
        intro fS fC
        have hfc : ∀ r : UntestedIdx N,
            selectBit ((eXP.symm (fS, fC)).1 (untestedIndex S r))
              ((eXP.symm (fS, fC)).2 (untestedIndex S r)) =
            selectBit (fC r).1 (fC r).2 := by
          intro r
          simp [eXP, splitTestEquiv_symm_untested]
        simp_rw [hfc]
        by_cases hy : (fun r => selectBit (fC r).1 (fC r).2) = y
        · simp only [hy, ↓reduceIte]
          refine Finset.prod_congr rfl fun r _ => ?_
          have hr := congrFun hy r
          simp only [hr, ↓reduceIte]
        · simp only [hy, ↓reduceIte]
          have hex : ∃ r : UntestedIdx N, selectBit (fC r).1 (fC r).2 ≠ y r := by
            by_contra hall
            push Not at hall
            exact hy (funext hall)
          rcases hex with ⟨r₀, hr₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀])
      simp_rw [hfactor]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have hprod_unt :
          (∑ fC : UntestedIdx N → (Bool × Bool) × Bool, ∏ r : UntestedIdx N,
            if selectBit (fC r).1 (fC r).2 = y r then
              (if g r = some (y r) ∨ g r = none then (1 / 2 : ℝ) else 0)
            else 0) =
          ∏ r : UntestedIdx N, ∑ cb : (Bool × Bool) × Bool,
            if selectBit cb.1 cb.2 = y r then
              (if g r = some (y r) ∨ g r = none then (1 / 2 : ℝ) else 0)
            else 0 :=
        (Fintype.prod_sum (fun (r : UntestedIdx N) (cb : (Bool × Bool) × Bool) =>
          if selectBit cb.1 cb.2 = y r then
            (if g r = some (y r) ∨ g r = none then (1 / 2 : ℝ) else 0)
          else 0)).symm
      rw [hprod_unt]
      have hsite_sum : ∀ r : UntestedIdx N,
          (∑ cb : (Bool × Bool) × Bool,
            if selectBit cb.1 cb.2 = y r then
              (if g r = some (y r) ∨ g r = none then (1 / 2 : ℝ) else 0)
            else 0) =
          8 * (if g r = some (y r) ∨ g r = none then (1 / 4 : ℝ) else 0) := by
        intro r
        have hcnt : (∑ cb : (Bool × Bool) × Bool,
            if selectBit cb.1 cb.2 = y r then (1 : ℝ) else 0) = 4 := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, selectBit_eq]
          cases y r <;> norm_num
        by_cases hg : g r = some (y r) ∨ g r = none
        · simp only [hg, ↓reduceIte]
          have hmul : (∑ cb : (Bool × Bool) × Bool,
              if selectBit cb.1 cb.2 = y r then (1 / 2 : ℝ) else 0) =
              (1 / 2 : ℝ) * ∑ cb : (Bool × Bool) × Bool,
                if selectBit cb.1 cb.2 = y r then (1 : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun cb _ => by split_ifs <;> ring
          rw [hmul, hcnt]; norm_num
        · simp [hg]
      simp_rw [hsite_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have hpow : (((Fintype.card (Bool × Bool) * 2 : ℕ) ^ Nat.sqrt N : ℕ) : ℝ) *
          (8 : ℝ) ^ (N - Nat.sqrt N) = (8 : ℝ) ^ N := by
        have hle : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
        rw [show Fintype.card (Bool × Bool) * 2 = 8 by decide]
        push_cast
        rw [← pow_add, Nat.add_sub_of_le hle]
      rw [← mul_assoc, hpow]
    simp_rw [hsum_S, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc_ne : (Fintype.card (TestSubset N) : ℝ) ≠ 0 :=
      ne_of_gt (by exact_mod_cast card_testSubset_pos N)
    have h8_ne : (8 : ℝ) ^ N ≠ 0 := by positivity
    field_simp

/-- Marginal ROT completeness at every produced instance `r₀ : UntestedIdx N`:
Alice receives `some y₀` with probability `1/4`, `none` (`NULL`) with probability `1/4`,
and `some (!y₀)` with probability `0`. -/
theorem protocolASRParallel_marginal_complete (N : ℕ) (r₀ : UntestedIdx N) :
    (∀ y₀ : Bool,
      (∑ g : UntestedIdx N → Option Bool, ∑ y : UntestedIdx N → Bool,
        if g r₀ = some y₀ ∧ y r₀ = y₀ then
          (protocolASRParallel N).honestProb (some g) y
        else 0) = 1 / 4) ∧
    (∀ y₀ : Bool,
      (∑ g : UntestedIdx N → Option Bool, ∑ y : UntestedIdx N → Bool,
        if g r₀ = none ∧ y r₀ = y₀ then
          (protocolASRParallel N).honestProb (some g) y
        else 0) = 1 / 4) ∧
    (∀ y₀ : Bool,
      (∑ g : UntestedIdx N → Option Bool, ∑ y : UntestedIdx N → Bool,
        if g r₀ = some (!y₀) ∧ y r₀ = y₀ then
          (protocolASRParallel N).honestProb (some g) y
        else 0) = 0) := by
  classical
  have hcomp := (protocolASRParallel_complete N).2
  let eG : (UntestedIdx N → Option Bool) ≃
      (({ r : UntestedIdx N // r ≠ r₀ } → Option Bool) × Option Bool) :=
    { toFun := fun g => (fun r => g r.1, g r₀)
      invFun := fun p r => if h : r = r₀ then p.2 else p.1 ⟨r, h⟩
      left_inv := fun g => by funext r; by_cases h : r = r₀ <;> simp [h]
      right_inv := fun ⟨f, u⟩ => Prod.ext (funext fun ⟨r, hr⟩ => by simp [hr]) (by simp) }
  let eY : (UntestedIdx N → Bool) ≃ (({ r : UntestedIdx N // r ≠ r₀ } → Bool) × Bool) :=
    { toFun := fun y => (fun r => y r.1, y r₀)
      invFun := fun p r => if h : r = r₀ then p.2 else p.1 ⟨r, h⟩
      left_inv := fun y => by funext r; by_cases h : r = r₀ <;> simp [h]
      right_inv := fun ⟨f, b⟩ => Prod.ext (funext fun ⟨r, hr⟩ => by simp [hr]) (by simp) }
  have hmarg : ∀ (o : Option Bool) (y₀ : Bool),
      (∑ g : UntestedIdx N → Option Bool, ∑ y : UntestedIdx N → Bool,
        if g r₀ = o ∧ y r₀ = y₀ then
          (protocolASRParallel N).honestProb (some g) y
        else 0) =
      if o = some y₀ ∨ o = none then (1 / 4 : ℝ) else 0 := by
    intro o y₀
    simp_rw [hcomp]
    rw [← Equiv.sum_comp eG.symm, Fintype.sum_prod_type]
    have hg0 : ∀ f : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
        (∑ u : Option Bool, ∑ y : UntestedIdx N → Bool,
          if (eG.symm (f, u)) r₀ = o ∧ y r₀ = y₀ then
            ∏ r : UntestedIdx N,
              if (eG.symm (f, u)) r = some (y r) ∨ (eG.symm (f, u)) r = none
              then (1 / 4 : ℝ) else 0
          else 0) =
        ∑ y : UntestedIdx N → Bool,
          if y r₀ = y₀ then
            ∏ r : UntestedIdx N,
              if (eG.symm (f, o)) r = some (y r) ∨ (eG.symm (f, o)) r = none
              then (1 / 4 : ℝ) else 0
          else 0 := by
      intro f
      rw [Finset.sum_eq_single o]
      · refine Finset.sum_congr rfl fun y _ => by simp [eG]
      · intro u _ hne
        refine Finset.sum_eq_zero fun y _ => by simp [eG, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hg0]
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
    have hy0 : ∀ fY : { r : UntestedIdx N // r ≠ r₀ } → Bool,
        (∑ b : Bool, ∑ fG : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
          if (eY.symm (fY, b)) r₀ = y₀ then
            ∏ r : UntestedIdx N,
              if (eG.symm (fG, o)) r = some ((eY.symm (fY, b)) r) ∨ (eG.symm (fG, o)) r = none
              then (1 / 4 : ℝ) else 0
          else 0) =
        ∑ fG : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
          (if o = some y₀ ∨ o = none then (1 / 4 : ℝ) else 0) *
            ∏ r : { r : UntestedIdx N // r ≠ r₀ },
              if fG r = some (fY r) ∨ fG r = none then (1 / 4 : ℝ) else 0 := by
      intro fY
      rw [Finset.sum_eq_single y₀]
      · refine Finset.sum_congr rfl fun fG _ => ?_
        have hby : (eY.symm (fY, y₀)) r₀ = y₀ := by simp [eY]
        simp only [hby, ↓reduceIte]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have h0g : (eG.symm (fG, o)) r₀ = o := by simp [eG]
        rw [h0g, hby]
        congr 1
        let emb : { r : UntestedIdx N // r ≠ r₀ } ≃
            { r : UntestedIdx N // r ∈ Finset.univ.erase r₀ } :=
          { toFun := fun ⟨r, hr⟩ => ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
            invFun := fun ⟨r, hr⟩ => ⟨r, (Finset.mem_erase.mp hr).1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Finset.prod_attach (Finset.univ.erase r₀), ← Equiv.prod_comp emb.symm]
        refine Finset.prod_congr rfl fun ⟨r, hr⟩ _ => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        simp [emb, eG, eY, hne]
      · intro b _ hne
        refine Finset.sum_eq_zero fun fG _ => by
          have hby : (eY.symm (fY, b)) r₀ = b := by simp [eY]
          simp [hby, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hy0, ← Finset.mul_sum]
    have hrest :
        (∑ fY : { r : UntestedIdx N // r ≠ r₀ } → Bool,
          ∑ fG : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
            ∏ r : { r : UntestedIdx N // r ≠ r₀ },
              if fG r = some (fY r) ∨ fG r = none then (1 / 4 : ℝ) else 0) = 1 := by
      have hpair :
          (∑ fY : { r : UntestedIdx N // r ≠ r₀ } → Bool,
            ∑ fG : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
              ∏ r : { r : UntestedIdx N // r ≠ r₀ },
                if fG r = some (fY r) ∨ fG r = none then (1 / 4 : ℝ) else 0) =
          ∑ p : { r : UntestedIdx N // r ≠ r₀ } → Option Bool × Bool,
            ∏ r : { r : UntestedIdx N // r ≠ r₀ },
              if (p r).1 = some (p r).2 ∨ (p r).1 = none then (1 / 4 : ℝ) else 0 := by
        let eP : (({ r : UntestedIdx N // r ≠ r₀ } → Bool) ×
              ({ r : UntestedIdx N // r ≠ r₀ } → Option Bool)) ≃
            ({ r : UntestedIdx N // r ≠ r₀ } → Option Bool × Bool) :=
          { toFun := fun ⟨fY, fG⟩ r => (fG r, fY r)
            invFun := fun p => (fun r => (p r).2, fun r => (p r).1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eP.symm]
        rfl
      rw [hpair, ← Fintype.prod_sum
        (fun (_ : { r : UntestedIdx N // r ≠ r₀ }) (c : Option Bool × Bool) =>
          if c.1 = some c.2 ∨ c.1 = none then (1 / 4 : ℝ) else 0)]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool]
      norm_num
    rw [hrest, mul_one]
  refine ⟨fun y₀ => ?_, fun y₀ => ?_, fun y₀ => ?_⟩
  · simpa using hmarg (some y₀) y₀
  · simpa using hmarg none y₀
  · rw [hmarg (some (!y₀)) y₀]
    cases y₀ <;> simp

end Papers.arxiv_2507_04015

