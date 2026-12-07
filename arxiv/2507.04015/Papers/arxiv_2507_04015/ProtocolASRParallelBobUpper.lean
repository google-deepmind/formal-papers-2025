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
import Papers.arxiv_2507_04015.ProtocolASRBobUpper

/-!
# Cheating Bob Upper Bound for Parallel Protocol 4 (Lemma C.2, Part 1)

Defines dishonest Bob's average per-instance cheating probability `asrParallelBobCheatingProb`
in the literal `N - ⌊√N⌋`-instance parallel formulation `protocolASRParallel N` of Protocol 4
(`main.tex:458-504, 818-829`), and proves the quantitative finite-`N` upper bound
`protocolASRParallel_bobCheatingProb_le_diag` converging to `3/4` as `N → ∞`.

## Main definitions

* `asrParallelBobInstanceProb`: dishonest Bob's success probability on ROT instance `r`.
* `asrParallelBobSuccessProb`: average per-instance success probability across `r : UntestedIdx N`.
* `asrParallelBobCheatingProb`: optimal average per-instance cheating probability `P_B^*(N)`.

## Main results

* `protocolASRParallel_bobCheatingProb_le_diag`: finite-`N` upper bound approaching `3/4`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Dishonest Bob success probability in parallel Protocol 4 -/

/-- Dishonest Bob's success probability on ROT instance `r : UntestedIdx N` under cheating
strategy `S` in parallel Protocol 4 (Alice does not abort and `b r = assertBit (f r)`). -/
noncomputable def asrParallelBobInstanceProb (N : ℕ) (r : UntestedIdx N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) : ℝ :=
  ∑ f : UntestedIdx N → Option Bool, ∑ b : UntestedIdx N → Bool,
    if b r = assertBit (f r) then (protocolASRParallel N).bobCheatProb S (some f) b else 0

theorem asrParallelBobInstanceProb_eq (N : ℕ) (r : UntestedIdx N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    asrParallelBobInstanceProb N r S =
      ∑ f : UntestedIdx N → Option Bool, ∑ b : UntestedIdx N → Bool,
        if b r = assertBit (f r) then (protocolASRParallel N).bobCheatProb S (some f) b
        else 0 := by rfl

theorem asrParallelBobInstanceProb_nonneg (N : ℕ) (r : UntestedIdx N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    0 ≤ asrParallelBobInstanceProb N r S :=
  Finset.sum_nonneg fun f _ => Finset.sum_nonneg fun b _ => by
    split_ifs
    · exact (protocolASRParallel N).bobCheatProb_nonneg S (some f) b
    · exact le_rfl

theorem asrParallelBobInstanceProb_le_one (N : ℕ) (r : UntestedIdx N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    asrParallelBobInstanceProb N r S ≤ 1 := by
  calc asrParallelBobInstanceProb N r S
      ≤ ∑ f : UntestedIdx N → Option Bool, ∑ b : UntestedIdx N → Bool,
          (protocolASRParallel N).bobCheatProb S (some f) b := by
        refine Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun b _ => ?_
        split_ifs
        · exact le_rfl
        · exact (protocolASRParallel N).bobCheatProb_nonneg S (some f) b
    _ ≤ ∑ oA : Option (UntestedIdx N → Option Bool), ∑ b : UntestedIdx N → Bool,
          (protocolASRParallel N).bobCheatProb S oA b := by
        rw [Fintype.sum_option]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun b _ =>
          (protocolASRParallel N).bobCheatProb_nonneg S none b)
    _ = 1 := (protocolASRParallel N).sum_bobCheatProb S

/-- Average per-instance success probability of dishonest Bob in parallel Protocol 4 across all
`N - ⌊√N⌋` produced ROT instances (`N ≥ 2`). -/
noncomputable def asrParallelBobSuccessProb (N : ℕ) (_hN : 2 ≤ N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) : ℝ :=
  (Fintype.card (UntestedIdx N) : ℝ)⁻¹ *
    ∑ r : UntestedIdx N, asrParallelBobInstanceProb N r S

theorem asrParallelBobSuccessProb_eq (N : ℕ) (hN : 2 ≤ N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    asrParallelBobSuccessProb N hN S =
      (Fintype.card (UntestedIdx N) : ℝ)⁻¹ *
        ∑ r : UntestedIdx N, asrParallelBobInstanceProb N r S := by rfl

theorem asrParallelBobSuccessProb_nonneg (N : ℕ) (hN : 2 ≤ N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    0 ≤ asrParallelBobSuccessProb N hN S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun r _ => asrParallelBobInstanceProb_nonneg N r S)

theorem asrParallelBobSuccessProb_le_one (N : ℕ) (hN : 2 ≤ N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    asrParallelBobSuccessProb N hN S ≤ 1 := by
  have hpos : (0 : ℝ) < (Fintype.card (UntestedIdx N) : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (sub_sqrt_pos_iff N).mpr hN
  calc asrParallelBobSuccessProb N hN S
      ≤ (Fintype.card (UntestedIdx N) : ℝ)⁻¹ * ∑ _r : UntestedIdx N, (1 : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ =>
          asrParallelBobInstanceProb_le_one N r S) (inv_nonneg.mpr (le_of_lt hpos))
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ (ne_of_gt hpos)

/-- Optimal average per-instance cheating probability `P_B^*(N)` of dishonest Bob in parallel
Protocol 4 (`N ≥ 2`). -/
noncomputable def asrParallelBobCheatingProb (N : ℕ) (hN : 2 ≤ N) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool),
    p = asrParallelBobSuccessProb N hN S }

theorem asrParallelBobCheatingProb_bddAbove (N : ℕ) (hN : 2 ≤ N) :
    BddAbove { p : ℝ | ∃ S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool),
      p = asrParallelBobSuccessProb N hN S } :=
  ⟨1, by rintro p ⟨S, rfl⟩; exact asrParallelBobSuccessProb_le_one N hN S⟩

theorem asrParallelBobSuccessProb_le_cheatingProb (N : ℕ) (hN : 2 ≤ N)
    (S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool)) :
    asrParallelBobSuccessProb N hN S ≤ asrParallelBobCheatingProb N hN :=
  le_csSup (asrParallelBobCheatingProb_bddAbove N hN) ⟨S, rfl⟩

theorem asrParallelBobCheatingProb_le {N : ℕ} {hN : 2 ≤ N} {c : ℝ}
    (h : ∀ S : CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool),
      asrParallelBobSuccessProb N hN S ≤ c) :
    asrParallelBobCheatingProb N hN ≤ c := by
  refine csSup_le ?_ ?_
  · refine ⟨asrParallelBobSuccessProb N hN
      (CheatingBob.honestWithPOVM (protocolASRParallel N) (protocolASRParallel N).measB), ?_⟩
    exact ⟨_, rfl⟩
  · rintro p ⟨S, rfl⟩; exact h S

/-! ### Block-diagonal trace contraction for cheating Bob in parallel Protocol 4 -/

private theorem star_mulVec_dotProduct_mulVec_parBob {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι κ ℂ) (E : Matrix ι ι ℂ) (v w : κ → ℂ) :
    star (V *ᵥ v) ⬝ᵥ (E *ᵥ (V *ᵥ w)) = star v ⬝ᵥ ((Vᴴ * E * V) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

private theorem asrPassAndSite_linear {N : ℕ} (S : TestSubset N) (r : UntestedIdx N)
    (xS : TestAnn N) (E : Matrix QubitPair QubitPair ℂ) (a b : ℂ)
    (hE : E = a • (1 : Matrix QubitPair QubitPair ℂ) + b • asrZXOp) :
    asrPassAndSite S r xS E =
      a • asrTestPassProj S xS + b • asrPassAndSite S r xS asrZXOp := by
  ext q₁ q₂
  simp only [asrPassAndSite_eq, asrTestPassProj_eq, tensorMat_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  let j := untestedIndex S r
  have hsplit : ∀ M : Matrix QubitPair QubitPair ℂ,
      (∏ i : Fin N,
        (if h : i ∈ S.1 then
            pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
          else if i = j then M else 1) (q₁ i) (q₂ i)) =
      M (q₁ j) (q₂ j) *
        ∏ i ∈ Finset.univ.erase j,
          (if h : i ∈ S.1 then
              pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
            else 1) (q₁ i) (q₂ i) := by
    intro M
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [untestedIndex_notMem S r, ↓reduceDIte, ↓reduceIte, j]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ untestedIndex S r := Finset.ne_of_mem_erase hi
    by_cases h1 : i ∈ S.1
    · simp [h1]
    · simp [h1, hne]
  have htest : (∏ i : Fin N,
        (if h : i ∈ S.1 then
            pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
          else 1) (q₁ i) (q₂ i)) =
      (1 : Matrix QubitPair QubitPair ℂ) (q₁ j) (q₂ j) *
        ∏ i ∈ Finset.univ.erase j,
          (if h : i ∈ S.1 then
              pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
            else 1) (q₁ i) (q₂ i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    simp [untestedIndex_notMem S r, j]
  rw [hsplit E, hsplit asrZXOp, htest, hE]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem asrParallelBob_pair_trace {N : ℕ} {B' MB2 : Type}
    [Fintype B'] [Fintype MB2]
    [DecidableEq (ASRMsgParallel N)]
    (U2 : Matrix (ASRMsgParallel N × B') (ASRMsgParallel N × B') ℂ)
    (P_B : Matrix B' B' ℂ)
    (V : TestSubset N → (TestAnn N × (UntestedIdx N → Bool)) →
      Matrix (ASRMsgParallel N × B') MB2 ℂ)
    (F : TestSubset N → (TestAnn N × (UntestedIdx N → Bool)) → Matrix MB2 MB2 ℂ)
    (hF : ∀ S_sub xp,
      F S_sub xp = (V S_sub xp)ᴴ *
        (U2ᴴ * ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B) * U2) *
        V S_sub xp)
    (ψ0Split : EuclideanSpace ℂ (QReg N × MB2))
    (ψBefore2 : EuclideanSpace ℂ (ASRAParallel N × (ASRMsgParallel N × B')))
    (hψBefore2 : ∀ (qA : QReg N) (S_sub : TestSubset N)
      (xp : TestAnn N × (UntestedIdx N → Bool)) (mb : ASRMsgParallel N × B'),
      ψBefore2.ofLp ((qA, S_sub, xp), mb) =
        ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
          (V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (qA, z))) mb)
    (eff : TestSubset N → (TestAnn N × (UntestedIdx N → Bool)) → Matrix (QReg N) (QReg N) ℂ)
    (P_A : Matrix (ASRAParallel N) (ASRAParallel N) ℂ)
    (hPA : ∀ a₁ a₂ : ASRAParallel N,
      P_A a₁ a₂ = if a₁.2 = a₂.2 then eff a₁.2.1 a₁.2.2 a₁.1 a₂.1 else 0) :
    ((P_A ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B)) *
      pureState (applyMat (liftB U2) ψBefore2)).trace =
    ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
      ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
        ((eff S_sub xp ⊗ₖ F S_sub xp) * pureState ψ0Split).trace := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (TestSubset N) : ℝ) := by
    exact_mod_cast card_testSubset_pos N
  have hcA : ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt hcard_pos)]
  let E2 : Matrix (ASRMsgParallel N × B') (ASRMsgParallel N × B') ℂ :=
    U2ᴴ * ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B) * U2
  have hconj : ((P_A ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B)) *
      pureState (applyMat (liftB U2) ψBefore2)).trace =
      ((P_A ⊗ₖ E2) * pureState ψBefore2).trace := by
    rw [pureState_applyMat, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    have hlift : (liftB (A := ASRAParallel N) U2)ᴴ *
        (P_A ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B)) * liftB U2 =
        P_A ⊗ₖ E2 := by
      have hlb : ∀ W : Matrix (ASRMsgParallel N × B') (ASRMsgParallel N × B') ℂ,
          liftB (A := ASRAParallel N) W = 1 ⊗ₖ W := fun W => by
        ext ⟨a₁, mb₁⟩ ⟨a₂, mb₂⟩
        simp [liftB_apply, kroneckerMap_apply, Matrix.one_apply]
      rw [liftB_conjTranspose, hlb, hlb]
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hlift]
  rw [hconj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ a₁ : ASRAParallel N,
      (∑ mb₁ : ASRMsgParallel N × B', ∑ x : ASRAParallel N × (ASRMsgParallel N × B'),
        (P_A ⊗ₖ E2) (a₁, mb₁) x * (ψBefore2.ofLp x * star (ψBefore2.ofLp (a₁, mb₁)))) =
      ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
        ∑ q₂ : QReg N, ∑ z₁ : MB2, ∑ z₂ : MB2,
          (eff a₁.2.1 a₁.2.2 a₁.1 q₂ * F a₁.2.1 a₁.2.2 z₁ z₂) *
            (ψ0Split.ofLp (q₂, z₂) * star (ψ0Split.ofLp (a₁.1, z₁))) := by
    rintro ⟨q₁, S_sub, xp⟩
    have hinner : ∀ mb₁ : ASRMsgParallel N × B',
        (∑ x : ASRAParallel N × (ASRMsgParallel N × B'),
          (P_A ⊗ₖ E2) ((q₁, S_sub, xp), mb₁) x *
            (ψBefore2.ofLp x * star (ψBefore2.ofLp ((q₁, S_sub, xp), mb₁)))) =
        ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
          ∑ q₂ : QReg N, ∑ mb₂ : ASRMsgParallel N × B',
            (eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) *
              ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁)) := by
      intro mb₁
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a₂ : ASRAParallel N,
          (∑ mb₂ : ASRMsgParallel N × B',
            (P_A ⊗ₖ E2) ((q₁, S_sub, xp), mb₁) (a₂, mb₂) *
              (ψBefore2.ofLp (a₂, mb₂) * star (ψBefore2.ofLp ((q₁, S_sub, xp), mb₁)))) =
          if a₂.2 = (S_sub, xp) then
            ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
              ∑ mb₂ : ASRMsgParallel N × B',
                (eff S_sub xp q₁ a₂.1 * E2 mb₁ mb₂) *
                  ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (a₂.1, z))) mb₂ *
                    star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))
          else 0 := by
        intro ⟨q₂, c₂⟩
        by_cases hc : c₂ = (S_sub, xp)
        · subst hc
          simp only [ite_true, kroneckerMap_apply, hPA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun mb₂ _ => ?_
          rw [hψBefore2 q₂ S_sub xp mb₂, hψBefore2 q₁ S_sub xp mb₁, star_mul]
          calc (eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) *
                ((((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                    (V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂) *
                  (star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁) *
                    star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹)))
              = ((((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) *
                  star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹)) *
                ((eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) *
                  ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                    star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))) := by ring
            _ = _ := by rw [hcA]
        · simp only [hc, ite_false]
          refine Finset.sum_eq_zero fun mb₂ _ => ?_
          simp [kroneckerMap_apply, hPA, Ne.symm hc]
      trans (∑ a₂ : ASRAParallel N,
          if a₂.2 = (S_sub, xp) then
            ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
              ∑ mb₂ : ASRMsgParallel N × B',
                (eff S_sub xp q₁ a₂.1 * E2 mb₁ mb₂) *
                  ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (a₂.1, z))) mb₂ *
                    star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))
          else 0)
      · exact Finset.sum_congr rfl fun a₂ _ => h1 a₂
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_eq_single (S_sub, xp)]
      · simp
      · intro c₂ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    trans (∑ mb₁ : ASRMsgParallel N × B',
        ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
          ∑ q₂ : QReg N, ∑ mb₂ : ASRMsgParallel N × B',
            (eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) *
              ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁)))
    · exact Finset.sum_congr rfl fun mb₁ _ => hinner mb₁
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    have hF_quad :
        (∑ mb₁ : ASRMsgParallel N × B', ∑ mb₂ : ASRMsgParallel N × B',
          (eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) *
            ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
              star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))) =
        eff S_sub xp q₁ q₂ *
          (star (fun z => ψ0Split.ofLp (q₁, z)) ⬝ᵥ
            (F S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z)))) := by
      have h1 : (∑ mb₁ : ASRMsgParallel N × B', ∑ mb₂ : ASRMsgParallel N × B',
            (eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) *
              ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                star ((V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))) =
          eff S_sub xp q₁ q₂ *
            (star (V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) ⬝ᵥ
              (E2 *ᵥ (V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))))) := by
        let v₁ := V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))
        let v₂ := V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))
        change (∑ mb₁, ∑ mb₂, (eff S_sub xp q₁ q₂ * E2 mb₁ mb₂) * (v₂ mb₂ * star (v₁ mb₁))) =
          eff S_sub xp q₁ q₂ * (star v₁ ⬝ᵥ (E2 *ᵥ v₂))
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mb₁ _ => Finset.sum_congr rfl fun mb₂ _ => by ring
      rw [h1, hF S_sub xp, star_mulVec_dotProduct_mulVec_parBob]
    rw [hF_quad]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
  trans (∑ a₁ : ASRAParallel N,
      ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
        ∑ q₂ : QReg N, ∑ z₁ : MB2, ∑ z₂ : MB2,
          (eff a₁.2.1 a₁.2.2 a₁.1 q₂ * F a₁.2.1 a₁.2.2 z₁ z₂) *
            (ψ0Split.ofLp (q₂, z₂) * star (ψ0Split.ofLp (a₁.1, z₁))))
  · exact Finset.sum_congr rfl fun a₁ _ => hcol a₁
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  simp_rw [Fintype.sum_prod_type (α₁ := TestSubset N)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S_sub _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xp _ => ?_
  simp only [kroneckerMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.sum_comm]

/-! ### Quantitative finite-`N` upper bound for cheating Bob in parallel Protocol 4 -/

/-- For any `ε ∈ (0, 1/8)` and `N ≥ 4` satisfying the `δ(N) ≤ ε/2` threshold, dishonest Bob's
optimal average per-instance cheating probability in parallel Protocol 4 is bounded by
`3/4 + (3/2) * (√ε + ε) + 2 * (1 - ε / 2) ^ √N + 2 * (1 - ε ^ 2) ^ √N`. -/
theorem protocolASRParallel_bobCheatingProb_le_diag
    (ε : ℝ) (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (N : ℕ) (hN4 : 4 ≤ N)
    (hdelta : ((Nat.sqrt N : ℝ) + 1) / ((N : ℝ) - (Nat.sqrt N : ℝ) - 1) ≤ ε / 2) :
    asrParallelBobCheatingProb N (by omega) ≤
      3 / 4 + (3 / 2) * (Real.sqrt ε + ε) +
        2 * (1 - ε / 2) ^ (Nat.sqrt N) + 2 * (1 - ε ^ 2) ^ (Nat.sqrt N) := by
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
  have hN : 2 ≤ N := by omega
  let k := Nat.sqrt N
  let D := asrDiagMat ε N
  let B := asrDiagBound ε N
  have hD_dom : ∀ (sr : TestSubset N × UntestedIdx N) (xS : TestAnn N) (sgn : Bool),
      (D sr - (if sgn then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xS asrZXOp).PosSemidef :=
    fun sr xS sgn => asrDiagMat_dom ε hε0 N sr xS sgn
  have hD_avg_le : (((B : ℝ) : ℂ) • (1 : Matrix (QReg N) (QReg N) ℂ) -
      (((Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ sr : TestSubset N × UntestedIdx N, D sr).PosSemidef :=
    asrDiagMat_avg_le ε hε0 hε8 N hN4 hdelta
  refine asrParallelBobCheatingProb_le fun S => ?_
  let B' := Fin (S.ancDim + 1)
  let uA : Fin 3 → Matrix (ASRAParallel N × ASRMsgParallel N)
      (ASRAParallel N × ASRMsgParallel N) ℂ :=
    (protocolASRParallel N).unitaryA
  let uB : Fin 3 → Matrix (ASRMsgParallel N × B') (ASRMsgParallel N × B') ℂ := S.unitaryB
  have huB : ∀ r : Fin 3, uB r ∈ unitaryGroup (ASRMsgParallel N × B') ℂ := S.unitaryB_mem
  let ψ0 : EuclideanSpace ℂ (ASRMsgParallel N × B') :=
    applyMat (uB 0) (prodState (basisKet (defaultASRMsgParallel N)) S.initB)
  have hnormψ0 : ‖ψ0‖ = 1 := by
    rw [norm_applyMat (huB 0), norm_prodState, norm_basisKet, S.initB_norm, one_mul]
  let U2 : Matrix (ASRMsgParallel N × B') (ASRMsgParallel N × B') ℂ := uB 2
  let P_B (r : UntestedIdx N) (g : Bool) : Matrix B' B' ℂ :=
    ∑ b : UntestedIdx N → Bool, if b r = g then S.measB.effect b else 0
  have hPB_psd : ∀ r g, (P_B r g).PosSemidef := fun r g =>
    Matrix.posSemidef_sum Finset.univ fun b _ => by
      split_ifs
      · exact S.measB.posSemidef b
      · exact PosSemidef.zero
  have hPB_sum : ∀ r, P_B r false + P_B r true = 1 := fun r => by
    dsimp only [P_B]
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ b : UntestedIdx N → Bool,
        (if b r = false then S.measB.effect b else 0) +
        (if b r = true then S.measB.effect b else 0) = S.measB.effect b := fun b => by
      cases b r <;> simp
    simp_rw [h1]
    exact S.measB.sum_effect
  let E2 (r : UntestedIdx N) (g : Bool) :
      Matrix (ASRMsgParallel N × B') (ASRMsgParallel N × B') ℂ :=
    U2ᴴ * ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B r g) * U2
  have hE2_psd : ∀ r g, (E2 r g).PosSemidef := fun r g =>
    (PosSemidef.one.kronecker (hPB_psd r g)).conjTranspose_mul_mul_same U2
  have hE2_sum : ∀ r, E2 r false + E2 r true = 1 := fun r => by
    dsimp only [E2]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.kronecker_add, hPB_sum r, one_kronecker_one,
      Matrix.mul_one]
    exact mem_unitaryGroup_iff'.mp (huB 2)
  let MB2 := (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))) × B'
  let _ : DecidableEq MB2 := Classical.decEq _
  let ψ0Split : EuclideanSpace ℂ (QReg N × MB2) :=
    WithLp.toLp 2 fun qb => ψ0.ofLp ((qb.1, qb.2.1), qb.2.2)
  have hnormψ0Split : ‖ψ0Split‖ = 1 := by
    let e0 : (QReg N × MB2) ≃ (ASRMsgParallel N × B') :=
      { toFun := fun ⟨q, m2, b'⟩ => ((q, m2), b')
        invFun := fun ⟨⟨q, m2⟩, b'⟩ => (q, (m2, b'))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hsq : ‖ψ0Split‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e0.symm]
      simpa only [← EuclideanSpace.norm_sq_eq, hnormψ0, one_pow] using
        (show ∑ x : ASRMsgParallel N × B', ‖ψ0Split.ofLp (e0.symm x)‖ ^ 2 =
            ∑ x, ‖ψ0.ofLp x‖ ^ 2 from rfl)
    nlinarith [norm_nonneg ψ0Split]
  let insS (S_sub : TestSubset N) : MB2 → ASRMsgParallel N × B' :=
    fun ⟨⟨S0', xp0'⟩, b'⟩ =>
      ((fun _ => (false, false), Equiv.swap (defaultTestSubset N) S_sub S0', xp0'), b')
  have hinsS_inj : ∀ S_sub, Function.Injective (insS S_sub) := by
    intro S_sub ⟨⟨s1, x1⟩, b1⟩ ⟨⟨s2, x2⟩, b2⟩ h
    simp only [insS, Prod.mk.injEq] at h
    exact Prod.ext
      (Prod.ext ((Equiv.swap (defaultTestSubset N) S_sub).injective h.1.2.1) h.1.2.2) h.2
  let V (S_sub : TestSubset N) (xp : TestAnn N × (UntestedIdx N → Bool)) :
      Matrix (ASRMsgParallel N × B') MB2 ℂ :=
    Matrix.of fun x z =>
      if x.1.2.2 = (fun _ => (false, false), fun _ => false) then
        uB 1 ((x.1.1, x.1.2.1, xp), x.2) (insS S_sub z)
      else 0
  let F (S_sub : TestSubset N) (xp : TestAnn N × (UntestedIdx N → Bool))
      (r : UntestedIdx N) (g : Bool) : Matrix MB2 MB2 ℂ :=
    (V S_sub xp)ᴴ * E2 r g * V S_sub xp
  have hF_psd : ∀ S_sub xp r g, (F S_sub xp r g).PosSemidef := fun S_sub xp r g =>
    (hE2_psd r g).conjTranspose_mul_mul_same (V S_sub xp)
  have hF_sum : ∀ (S_sub : TestSubset N) (r : UntestedIdx N),
      ∑ xp : TestAnn N × (UntestedIdx N → Bool), (F S_sub xp r false + F S_sub xp r true) = 1 := by
    intro S_sub r
    have hsum_g : ∀ xp : TestAnn N × (UntestedIdx N → Bool),
        F S_sub xp r false + F S_sub xp r true = (V S_sub xp)ᴴ * V S_sub xp := by
      intro xp; dsimp only [F]
      rw [← Matrix.add_mul, ← Matrix.mul_add, hE2_sum r, Matrix.mul_one]
    simp_rw [hsum_g]
    ext z₁ z₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply,
      Matrix.one_apply]
    let eY : (ASRMsgParallel N × B') ≃
        ((TestAnn N × (UntestedIdx N → Bool)) × ((QReg N × TestSubset N) × B')) :=
      { toFun := fun ⟨⟨q, S', xp⟩, b'⟩ => (xp, ((q, S'), b'))
        invFun := fun ⟨xp, ⟨q, S'⟩, b'⟩ => ((q, S', xp), b')
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
    have hcol : ∀ xp : TestAnn N × (UntestedIdx N → Bool),
        (∑ x : ASRMsgParallel N × B',
          star (if x.1.2.2 = (fun _ => (false, false), fun _ => false) then
              uB 1 ((x.1.1, x.1.2.1, xp), x.2) (insS S_sub z₁) else 0) *
            (if x.1.2.2 = (fun _ => (false, false), fun _ => false) then
              uB 1 ((x.1.1, x.1.2.1, xp), x.2) (insS S_sub z₂) else 0)) =
        ∑ w : (QReg N × TestSubset N) × B',
          star (uB 1 (eY.symm (xp, w)) (insS S_sub z₁)) *
            uB 1 (eY.symm (xp, w)) (insS S_sub z₂) := by
      intro xp
      rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ => (false, false), fun _ => false)]
      · refine Finset.sum_congr rfl fun ⟨⟨q, S'⟩, b'⟩ _ => by simp [eY]
      · intro xp0 _ hne
        refine Finset.sum_eq_zero fun ⟨⟨q, S'⟩, b'⟩ _ => by simp [eY, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcol]
    have hprod_sum :
        (∑ xp : TestAnn N × (UntestedIdx N → Bool),
          ∑ w : (QReg N × TestSubset N) × B',
            star (uB 1 (eY.symm (xp, w)) (insS S_sub z₁)) *
              uB 1 (eY.symm (xp, w)) (insS S_sub z₂)) =
        ∑ p : (TestAnn N × (UntestedIdx N → Bool)) × ((QReg N × TestSubset N) × B'),
          star (uB 1 (eY.symm p) (insS S_sub z₁)) *
            uB 1 (eY.symm p) (insS S_sub z₂) :=
      (Fintype.sum_prod_type (fun p : (TestAnn N × (UntestedIdx N → Bool)) ×
          ((QReg N × TestSubset N) × B') =>
        star (uB 1 (eY.symm p) (insS S_sub z₁)) * uB 1 (eY.symm p) (insS S_sub z₂))).symm
    rw [hprod_sum, Equiv.sum_comp eY.symm (fun x : ASRMsgParallel N × B' =>
      star (uB 1 x (insS S_sub z₁)) * uB 1 x (insS S_sub z₂))]
    have hu1 : (uB 1)ᴴ * uB 1 = 1 := mem_unitaryGroup_iff'.mp (huB 1)
    have hentry := congrFun (congrFun hu1 (insS S_sub z₁)) (insS S_sub z₂)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hentry
    rw [hentry]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · have hne : insS S_sub z₁ ≠ insS S_sub z₂ := fun h => hz (hinsS_inj S_sub h)
      simp [hz, hne]
  let initM0 : EuclideanSpace ℂ (ASRMsgParallel N) := basisKet (defaultASRMsgParallel N)
  let initState : EuclideanSpace ℂ (ASRAParallel N × (ASRMsgParallel N × B')) :=
    prodState (asrParallelInitA N) (prodState initM0 S.initB)
  let ψBefore2 : EuclideanSpace ℂ (ASRAParallel N × (ASRMsgParallel N × B')) :=
    applyMat (liftA (uA 2))
      (applyMat (liftB (uB 1))
        (applyMat (liftA (uA 1))
          (applyMat (liftB (uB 0)) initState)))
  have hψBefore2 : ∀ (qA : QReg N) (S_sub : TestSubset N)
      (xp : TestAnn N × (UntestedIdx N → Bool)) (mb : ASRMsgParallel N × B'),
      ψBefore2.ofLp ((qA, S_sub, xp), mb) =
        ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
          (V S_sub xp *ᵥ (fun z => ψ0Split.ofLp (qA, z))) mb := by
    intro qA S_sub xp ⟨m, b'⟩
    have hR0 : ∀ (a₁ : ASRAParallel N) (mb₁ : ASRMsgParallel N × B'),
        (applyMat (liftB (uB 0)) initState).ofLp (a₁, mb₁) =
        (asrParallelInitA N).ofLp a₁ * ψ0.ofLp mb₁ := by
      intro a₁ mb₁
      simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, ψ0, initState, initM0]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · simp only [ite_true, prodState_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mb' _ => by ring
      · intro a' _ hne
        refine Finset.sum_eq_zero fun mb' _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have huA1 : uA 1 = permUnitary (asrParallelAliceEquiv1 N) := by
      ext x y
      simp [uA, protocolASRParallel_unitaryA, permUnitary_apply, show (1 : Fin 3) ≠ 0 by decide]
    have huA2 : uA 2 = permUnitary (asrParallelAliceEquiv2 N) := by
      ext x y
      simp [uA, protocolASRParallel_unitaryA, permUnitary_apply, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
    dsimp only [ψBefore2]
    rw [huA2, applyMat_liftA_permUnitary_apply]
    simp only [asrParallelAliceEquiv2_symm_apply]
    let ψ1 : EuclideanSpace ℂ (ASRAParallel N × (ASRMsgParallel N × B')) :=
      applyMat (liftA (uA 1)) (applyMat (liftB (uB 0)) initState)
    change (applyMat (liftB (uB 1)) ψ1).ofLp ((qA, S_sub, m.2.2), (m.1, m.2.1, xp), b') = _
    simp only [applyMat_apply, mulVec, dotProduct, liftB_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (qA, S_sub, m.2.2)]
    · simp only [ite_true]
      have hA1 : ∀ mb' : ASRMsgParallel N × B',
          ψ1.ofLp ((qA, S_sub, m.2.2), mb') =
          if m.2.2 = (fun _ => (false, false), fun _ => false) ∧
             mb'.1.1 = (fun _ => (false, false)) then
            ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
              ψ0Split.ofLp (qA, ((Equiv.swap (defaultTestSubset N) S_sub mb'.1.2.1,
                mb'.1.2.2), mb'.2))
          else 0 := by
        intro ⟨⟨q', S', xp'⟩, b₂'⟩
        dsimp only [ψ1]
        rw [huA1, applyMat_liftA_permUnitary_apply, hR0]
        simp only [asrParallelAliceEquiv1_symm_apply, asrParallelInitA_apply, ψ0Split]
        by_cases h1 : m.2.2 = (fun _ => (false, false), fun _ => false) ∧
            q' = (fun _ => (false, false))
        · simp only [h1.1, h1.2, and_self, ite_true]
        · have h1' : ¬ (q' = (fun _ => (false, false)) ∧
              m.2.2 = (fun _ => (false, false), fun _ => false)) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
          simp only [h1, h1', ite_false, zero_mul]
      trans (∑ mb' : ASRMsgParallel N × B',
          uB 1 ((m.1, m.2.1, xp), b') mb' *
            (if m.2.2 = (fun _ => (false, false), fun _ => false) ∧
               mb'.1.1 = (fun _ => (false, false)) then
              ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
                ψ0Split.ofLp (qA, ((Equiv.swap (defaultTestSubset N) S_sub mb'.1.2.1,
                  mb'.1.2.2), mb'.2))
            else 0))
      · refine Finset.sum_congr rfl fun mb' _ => congrArg _ (hA1 mb')
      by_cases hm2 : m.2.2 = (fun _ => (false, false), fun _ => false)
      · simp only [hm2, true_and, V, Matrix.of_apply, ite_true, Finset.mul_sum]
        let eM : (ASRMsgParallel N × B') ≃ (QReg N × MB2) :=
          { toFun := fun p => (p.1.1, ((p.1.2.1, p.1.2.2), p.2))
            invFun := fun p => ((p.1, p.2.1.1, p.2.1.2), p.2.2)
            left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
        rw [← Equiv.sum_comp eM.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun _ => (false, false))]
        · let swMB2 : MB2 ≃ MB2 :=
            { toFun := fun z => ((Equiv.swap (defaultTestSubset N) S_sub z.1.1, z.1.2), z.2)
              invFun := fun z => ((Equiv.swap (defaultTestSubset N) S_sub z.1.1, z.1.2), z.2)
              left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
              right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
          rw [← Equiv.sum_comp swMB2]
          refine Finset.sum_congr rfl fun ⟨⟨S0', xp0'⟩, b₂'⟩ _ => ?_
          simp only [eM, swMB2, insS, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Equiv.swap_apply_self, ite_true]
          ring
        · intro q' _ hne
          refine Finset.sum_eq_zero fun z _ => by
            simp only [eM, Equiv.coe_fn_symm_mk, hne, ite_false, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hm2, false_and, ite_false, mul_zero, Finset.sum_const_zero, V, Matrix.of_apply,
          zero_mul]
    · intro a' _ hne
      refine Finset.sum_eq_zero fun mb' _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  let ψf : EuclideanSpace ℂ (ASRAParallel N × (ASRMsgParallel N × B')) :=
    (protocolASRParallel N).bobCheatState S
  have hstate_eq : ψf = applyMat (liftB U2) ψBefore2 := by
    dsimp only [ψf]
    rw [TwoPartyProtocol.bobCheatState_eq]
    have hinit : (protocolASRParallel N).initM = initM0 := by
      ext m; simp [protocolASRParallel_initM, initM0]
    change runRounds 3 uA uB
        (prodState (asrParallelInitA N) (prodState (protocolASRParallel N).initM S.initB)) = _
    rw [hinit, runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
    have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
    have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
    have huA0 : uA 0 = 1 := by ext x y; simp [uA, protocolASRParallel_unitaryA]
    have h2eq : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [h11, h00, huA0, liftA_one, applyMat_one, h2eq]
  have hinst_eval : ∀ r : UntestedIdx N,
      asrParallelBobInstanceProb N r S =
      (2 * (Fintype.card (TestSubset N) : ℝ))⁻¹ *
        ((∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re) +
          (∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            ((((if xor g (xp.2 r) then (-1 : ℂ) else 1) •
              asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r g) *
              pureState ψ0Split).trace.re)) := by
    intro r
    rw [asrParallelBobInstanceProb_eq]
    have hsplit_fg :
        (∑ f : UntestedIdx N → Option Bool, ∑ b : UntestedIdx N → Bool,
          if b r = assertBit (f r) then (protocolASRParallel N).bobCheatProb S (some f) b else 0) =
        (∑ b : UntestedIdx N → Bool, if b r = true then
          ∑ f : UntestedIdx N → Option Bool, if f r = none then
            (protocolASRParallel N).bobCheatProb S (some f) b else 0 else 0) +
        (∑ b : UntestedIdx N → Bool, if b r = false then
          ∑ f : UntestedIdx N → Option Bool, if f r = some false ∨ f r = some true then
            (protocolASRParallel N).bobCheatProb S (some f) b else 0 else 0) := by
      rw [Finset.sum_comm]
      have hsub : ∀ b : UntestedIdx N → Bool,
          (∑ f : UntestedIdx N → Option Bool,
            if b r = assertBit (f r) then (protocolASRParallel N).bobCheatProb S (some f) b
            else 0) =
          (if b r = true then ∑ f : UntestedIdx N → Option Bool, if f r = none then
            (protocolASRParallel N).bobCheatProb S (some f) b else 0 else 0) +
          (if b r = false then ∑ f : UntestedIdx N → Option Bool,
            if f r = some false ∨ f r = some true then
              (protocolASRParallel N).bobCheatProb S (some f) b else 0 else 0) := by
        intro b
        cases hb : b r
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun f _ => ?_
          cases f r <;> simp [assertBit_none, assertBit_some]
        · simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun f _ => ?_
          cases f r <;> simp [assertBit_none, assertBit_some]
      simp_rw [hsub, Finset.sum_add_distrib]
    rw [hsplit_fg]
    let PA_none : Matrix (ASRAParallel N) (ASRAParallel N) ℂ :=
      ∑ f : UntestedIdx N → Option Bool, if f r = none then
        (asrParallelMeasA N).effect (some f) else 0
    let PA_some : Matrix (ASRAParallel N) (ASRAParallel N) ℂ :=
      ∑ f : UntestedIdx N → Option Bool, if f r = some false ∨ f r = some true then
        (asrParallelMeasA N).effect (some f) else 0
    have htr_true :
        (∑ b : UntestedIdx N → Bool, if b r = true then
          ∑ f : UntestedIdx N → Option Bool, if f r = none then
            (protocolASRParallel N).bobCheatProb S (some f) b else 0 else 0) =
        ((PA_none ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B r true)) *
          pureState ψf).trace.re := by
      have hprob_eq : ∀ f b,
          (protocolASRParallel N).bobCheatProb S (some f) b =
          (((asrParallelMeasA N).effect (some f) ⊗ₖ
            ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
            pureState ψf).trace.re := fun f b => by
        rw [TwoPartyProtocol.bobCheatProb_eq]
        change jointProb (asrParallelMeasA N) S.measB ψf (some f) b = _
        simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
      simp_rw [hprob_eq]
      have hpull_f : ∀ b : UntestedIdx N → Bool,
          (∑ f : UntestedIdx N → Option Bool, if f r = none then
            (((asrParallelMeasA N).effect (some f) ⊗ₖ
              ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
              pureState ψf).trace.re else 0) =
          ((PA_none ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
            pureState ψf).trace.re := by
        intro b
        have hite : ∀ f : UntestedIdx N → Option Bool,
            (if f r = none then
              (((asrParallelMeasA N).effect (some f) ⊗ₖ
                ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
                pureState ψf).trace.re else 0) =
            (((if f r = none then (asrParallelMeasA N).effect (some f) else 0) ⊗ₖ
              ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
              pureState ψf).trace.re := fun f => by
          split_ifs <;> simp
        simp_rw [hite, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
        congr 3
        ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, PA_none, Finset.sum_mul]
      simp_rw [hpull_f]
      have hite_b : ∀ b : UntestedIdx N → Bool,
          (if b r = true then
            ((PA_none ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
              S.measB.effect b)) * pureState ψf).trace.re else 0) =
          ((PA_none ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
            (if b r = true then S.measB.effect b else 0))) * pureState ψf).trace.re := fun b => by
        split_ifs <;> simp
      simp_rw [hite_b, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
      congr 3
      ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, P_B, Matrix.one_apply, Finset.mul_sum]
    have htr_false :
        (∑ b : UntestedIdx N → Bool, if b r = false then
          ∑ f : UntestedIdx N → Option Bool, if f r = some false ∨ f r = some true then
            (protocolASRParallel N).bobCheatProb S (some f) b else 0 else 0) =
        ((PA_some ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B r false)) *
          pureState ψf).trace.re := by
      have hprob_eq : ∀ f b,
          (protocolASRParallel N).bobCheatProb S (some f) b =
          (((asrParallelMeasA N).effect (some f) ⊗ₖ
            ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
            pureState ψf).trace.re := fun f b => by
        rw [TwoPartyProtocol.bobCheatProb_eq]
        change jointProb (asrParallelMeasA N) S.measB ψf (some f) b = _
        simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
      simp_rw [hprob_eq]
      have hpull_f : ∀ b : UntestedIdx N → Bool,
          (∑ f : UntestedIdx N → Option Bool, if f r = some false ∨ f r = some true then
            (((asrParallelMeasA N).effect (some f) ⊗ₖ
              ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
              pureState ψf).trace.re else 0) =
          ((PA_some ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
            pureState ψf).trace.re := by
        intro b
        have hite : ∀ f : UntestedIdx N → Option Bool,
            (if f r = some false ∨ f r = some true then
              (((asrParallelMeasA N).effect (some f) ⊗ₖ
                ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
                pureState ψf).trace.re else 0) =
            (((if f r = some false ∨ f r = some true then
                (asrParallelMeasA N).effect (some f) else 0) ⊗ₖ
              ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ S.measB.effect b)) *
              pureState ψf).trace.re := fun f => by
          split_ifs <;> simp
        simp_rw [hite, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
        congr 3
        ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, PA_some, Finset.sum_mul]
      simp_rw [hpull_f]
      have hite_b : ∀ b : UntestedIdx N → Bool,
          (if b r = false then
            ((PA_some ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
              S.measB.effect b)) * pureState ψf).trace.re else 0) =
          ((PA_some ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ
            (if b r = false then S.measB.effect b else 0))) * pureState ψf).trace.re := fun b => by
        split_ifs <;> simp
      simp_rw [hite_b, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
      congr 3
      ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, P_B, Matrix.one_apply, Finset.mul_sum]
    rw [htr_true, htr_false]
    let eff (g : Bool) (S_sub : TestSubset N) (xp : TestAnn N × (UntestedIdx N → Bool)) :
        Matrix (QReg N) (QReg N) ℂ :=
      (2⁻¹ : ℂ) • asrTestPassProj S_sub xp.1 +
      (2⁻¹ : ℂ) • ((if xor g (xp.2 r) then (-1 : ℂ) else 1) •
        asrPassAndSite S_sub r xp.1 asrZXOp)
    have hPA_none : ∀ a₁ a₂ : ASRAParallel N,
        PA_none a₁ a₂ = if a₁.2 = a₂.2 then eff true a₁.2.1 a₁.2.2 a₁.1 a₂.1 else 0 := by
      intro ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
      dsimp only [PA_none]
      simp only [Matrix.sum_apply]
      have h1 : ∀ f : UntestedIdx N → Option Bool,
          (if f r = none then (asrParallelMeasA N).effect (some f) else 0) (q₁, c₁) (q₂, c₂) =
          if c₁ = c₂ then
            (if f r = none then asrParallelPassEffect c₁.1 c₁.2.1 c₁.2.2 f else 0) q₁ q₂
          else 0 := fun f => by
        by_cases h : c₁ = c₂
        · subst h; simp only [ite_true]
          by_cases hf : f r = none
          · simp only [hf, ite_true, asrParallelMeasA_effect_apply]
            rfl
          · simp [hf]
        · by_cases hf : f r = none
          · simp only [hf, ite_true, asrParallelMeasA_effect_apply]
            simp [h]
          · simp [hf, h]
      simp_rw [h1]
      by_cases h : c₁ = c₂
      · subst h; simp only [ite_true, ← Matrix.sum_apply, asrParallelPassEffect_sum_single]
        have hsite := (asrSiteEffect_assert_eq (c₁.2.2 r)).2
        have hlin := asrPassAndSite_linear c₁.1 r c₁.2.1
          (asrSiteEffect (c₁.2.2 r) none) (2⁻¹ : ℂ)
          (if c₁.2.2 r then (2⁻¹ : ℂ) else (-2⁻¹ : ℂ)) hsite
        rw [hlin]
        dsimp only [eff]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        cases c₁.2.2 r <;> simp
      · simp [h]
    have hPA_some : ∀ a₁ a₂ : ASRAParallel N,
        PA_some a₁ a₂ = if a₁.2 = a₂.2 then eff false a₁.2.1 a₁.2.2 a₁.1 a₂.1 else 0 := by
      intro ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
      dsimp only [PA_some]
      simp only [Matrix.sum_apply]
      have hsplit_f :
          (∑ f : UntestedIdx N → Option Bool,
            (if f r = some false ∨ f r = some true then (asrParallelMeasA N).effect (some f)
              else 0) (q₁, c₁) (q₂, c₂)) =
          (∑ f : UntestedIdx N → Option Bool,
            (if f r = some false then (asrParallelMeasA N).effect (some f) else 0)
              (q₁, c₁) (q₂, c₂)) +
          (∑ f : UntestedIdx N → Option Bool,
            (if f r = some true then (asrParallelMeasA N).effect (some f) else 0)
              (q₁, c₁) (q₂, c₂)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        cases f r with
        | none => simp
        | some b => cases b <;> simp
      rw [hsplit_f]
      have h1 : ∀ (o : Option Bool) (f : UntestedIdx N → Option Bool),
          (if f r = o then (asrParallelMeasA N).effect (some f) else 0) (q₁, c₁) (q₂, c₂) =
          if c₁ = c₂ then
            (if f r = o then asrParallelPassEffect c₁.1 c₁.2.1 c₁.2.2 f else 0) q₁ q₂
          else 0 := fun o f => by
        by_cases h : c₁ = c₂
        · subst h; simp only [ite_true]
          by_cases hf : f r = o
          · simp only [hf, ite_true, asrParallelMeasA_effect_apply]
            rfl
          · simp [hf]
        · by_cases hf : f r = o
          · simp only [hf, ite_true, asrParallelMeasA_effect_apply]
            simp [h]
          · simp [hf, h]
      simp_rw [h1]
      by_cases h : c₁ = c₂
      · subst h; simp only [ite_true, ← Matrix.sum_apply, asrParallelPassEffect_sum_single]
        rw [← Matrix.add_apply]
        have hadd : asrPassAndSite c₁.1 r c₁.2.1 (asrSiteEffect (c₁.2.2 r) (some false)) +
            asrPassAndSite c₁.1 r c₁.2.1 (asrSiteEffect (c₁.2.2 r) (some true)) =
            asrPassAndSite c₁.1 r c₁.2.1
              (asrSiteEffect (c₁.2.2 r) (some false) +
                asrSiteEffect (c₁.2.2 r) (some true)) := by
          ext u₁ u₂
          simp only [Matrix.add_apply, asrPassAndSite_eq, tensorMat_apply]
          let j := untestedIndex c₁.1 r
          have hspl : ∀ E : Matrix QubitPair QubitPair ℂ,
              (∏ i : Fin N,
                (if h : i ∈ c₁.1.1 then
                    pureState (asrPsi (c₁.2.1 ((c₁.1.1.orderIsoOfFin c₁.1.2).symm ⟨i, h⟩)))
                  else if i = j then E else 1) (u₁ i) (u₂ i)) =
              E (u₁ j) (u₂ j) *
                ∏ i ∈ Finset.univ.erase j,
                  (if h : i ∈ c₁.1.1 then
                      pureState (asrPsi (c₁.2.1 ((c₁.1.1.orderIsoOfFin c₁.1.2).symm ⟨i, h⟩)))
                    else 1) (u₁ i) (u₂ i) := by
            intro E
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [untestedIndex_notMem c₁.1 r, ↓reduceDIte, ↓reduceIte, j]
            congr 1
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ untestedIndex c₁.1 r := Finset.ne_of_mem_erase hi
            by_cases h1 : i ∈ c₁.1.1
            · simp [h1]
            · simp [h1, hne]
          rw [hspl _, hspl _, hspl _]
          simp only [Matrix.add_apply]; ring
        rw [hadd]
        have hsite := (asrSiteEffect_assert_eq (c₁.2.2 r)).1
        have hlin := asrPassAndSite_linear c₁.1 r c₁.2.1
          (asrSiteEffect (c₁.2.2 r) (some false) + asrSiteEffect (c₁.2.2 r) (some true))
          (2⁻¹ : ℂ) (if c₁.2.2 r then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ)) hsite
        rw [hlin]
        dsimp only [eff]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        cases c₁.2.2 r <;> simp
      · simp [h]
    have htr_pair_true := asrParallelBob_pair_trace U2 (P_B r true) V
      (fun S_sub xp => F S_sub xp r true)
      (fun _ _ => rfl) ψ0Split ψBefore2 hψBefore2 (eff true) PA_none hPA_none
    have htr_pair_false := asrParallelBob_pair_trace U2 (P_B r false) V
      (fun S_sub xp => F S_sub xp r false) (fun _ _ => rfl) ψ0Split ψBefore2 hψBefore2
      (eff false) PA_some hPA_some
    rw [← hstate_eq] at htr_pair_true htr_pair_false
    rw [htr_pair_true, htr_pair_false]
    have hcomb_sum :
        ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
          ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
            ((eff true S_sub xp ⊗ₖ F S_sub xp r true) * pureState ψ0Split).trace =
        ((2 * (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
          ((∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
              ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r true) * pureState ψ0Split).trace) +
           (∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
              ((((if xor true (xp.2 r) then (-1 : ℂ) else 1) •
                asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r true) *
                pureState ψ0Split).trace)) := by
      have hterm : ∀ S_sub xp,
          ((eff true S_sub xp ⊗ₖ F S_sub xp r true) * pureState ψ0Split).trace =
          (2⁻¹ : ℂ) *
            (((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r true) * pureState ψ0Split).trace +
             ((((if xor true (xp.2 r) then (-1 : ℂ) else 1) •
               asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r true) *
               pureState ψ0Split).trace) := by
        intro S_sub xp
        dsimp only [eff]
        rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.add_mul,
          Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, smul_eq_mul,
          smul_eq_mul, mul_add]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      push_cast; rw [mul_inv]; ring
    have hcomb_sum_f :
        ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ *
          ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
            ((eff false S_sub xp ⊗ₖ F S_sub xp r false) * pureState ψ0Split).trace =
        ((2 * (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
          ((∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
              ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r false) * pureState ψ0Split).trace) +
           (∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
              ((((if xor false (xp.2 r) then (-1 : ℂ) else 1) •
                asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r false) *
                pureState ψ0Split).trace)) := by
      have hterm : ∀ S_sub xp,
          ((eff false S_sub xp ⊗ₖ F S_sub xp r false) * pureState ψ0Split).trace =
          (2⁻¹ : ℂ) *
            (((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r false) * pureState ψ0Split).trace +
             ((((if xor false (xp.2 r) then (-1 : ℂ) else 1) •
               asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r false) *
               pureState ψ0Split).trace) := by
        intro S_sub xp
        dsimp only [eff]
        rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker, Matrix.add_mul,
          Matrix.smul_mul, Matrix.smul_mul, trace_add, trace_smul, trace_smul, smul_eq_mul,
          smul_eq_mul, mul_add]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      push_cast; rw [mul_inv]; ring
    rw [hcomb_sum, hcomb_sum_f, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, ← mul_add]
    congr 1
    simp only [Complex.add_re, Complex.re_sum, Fintype.sum_bool]
    have hsplit_inner : ∀ S_sub : TestSubset N,
        (∑ xp : TestAnn N × (UntestedIdx N → Bool),
          (((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r true) * pureState ψ0Split).trace.re +
           ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r false) * pureState ψ0Split).trace.re)) =
        ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
          ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re := by
      intro S_sub; refine Finset.sum_congr rfl fun xp _ => ?_
      rw [Fintype.sum_bool]
    have hsplit_inner2 : ∀ S_sub : TestSubset N,
        (∑ xp : TestAnn N × (UntestedIdx N → Bool),
          (((((if xor true (xp.2 r) then (-1 : ℂ) else 1) •
              asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r true) *
            pureState ψ0Split).trace.re +
           ((((if xor false (xp.2 r) then (-1 : ℂ) else 1) •
              asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r false) *
            pureState ψ0Split).trace.re)) =
        ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
          ((((if xor g (xp.2 r) then (-1 : ℂ) else 1) •
            asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r g) *
            pureState ψ0Split).trace.re := by
      intro S_sub; refine Finset.sum_congr rfl fun xp _ => ?_
      rw [Fintype.sum_bool]
    have hreord : ∀ (A1 A2 B1 B2 : ℝ), (A1 + A2) + (B1 + B2) = (A1 + B1) + (A2 + B2) :=
      fun _ _ _ _ => by ring
    rw [hreord]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S_sub _ => ?_
      rw [← Finset.sum_add_distrib]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S_sub _ => ?_
      rw [← Finset.sum_add_distrib]
  -- Average over `r : UntestedIdx N` and apply `asrTestPassProj_le_one`, `hD_dom`, and `hD_avg_le`.
  have hsub_kron : ∀ {α β : Type} (X Y : Matrix α α ℂ) (Z : Matrix β β ℂ),
      (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := fun X Y Z => by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kroneckerMap_apply, sub_mul]
  have htr1 : ((1 : Matrix (QReg N × MB2) (QReg N × MB2) ℂ) * pureState ψ0Split).trace = 1 := by
    rw [Matrix.one_mul, trace_pureState]
    have hsq : ‖ψ0Split‖ ^ 2 = 1 := by rw [hnormψ0Split, one_pow]
    exact_mod_cast hsq
  have hpass_le : ∀ r : UntestedIdx N,
      (∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
        ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re) ≤
      (Fintype.card (TestSubset N) : ℝ) := by
    intro r
    have h1 : (∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
          ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re) ≤
        ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
          (((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re := by
      refine Finset.sum_le_sum fun S_sub _ => Finset.sum_le_sum fun xp _ =>
        Finset.sum_le_sum fun g _ => ?_
      have hpsd : (((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj S_sub xp.1) ⊗ₖ
          F S_sub xp r g).PosSemidef :=
        (asrTestPassProj_le_one S_sub xp.1).kronecker (hF_psd S_sub xp r g)
      have hnn := trace_mul_posSemidef_re_nonneg hpsd (posSemidef_pureState ψ0Split)
      rw [hsub_kron, Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
      linarith
    have hsum1 : ∀ S_sub : TestSubset N,
        (∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
          (((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ F S_sub xp r g) *
            pureState ψ0Split).trace.re) = 1 := by
      intro S_sub
      have hc : (∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            (((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace) =
          ((1 : Matrix (QReg N × MB2) (QReg N × MB2) ℂ) * pureState ψ0Split).trace := by
        simp_rw [Fintype.sum_bool, ← trace_add, ← Matrix.add_mul, ← Matrix.kronecker_add]
        rw [← trace_sum, ← Finset.sum_mul]
        congr 2
        rw [← one_kronecker_one, ← hF_sum S_sub r]
        ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.add_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xp _ => by ring
      have hc' : (∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            (((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ F S_sub xp r g) *
              pureState ψ0Split).trace.re) =
          (((1 : Matrix (QReg N × MB2) (QReg N × MB2) ℂ) * pureState ψ0Split).trace).re := by
        simp_rw [← Complex.re_sum]
        rw [hc]
      rw [hc', htr1, Complex.one_re]
    calc _ ≤ ∑ _S_sub : TestSubset N, (1 : ℝ) := by
          refine le_trans h1 ?_
          exact le_of_eq (Finset.sum_congr rfl fun S_sub _ => hsum1 S_sub)
      _ = (Fintype.card (TestSubset N) : ℝ) := by simp
  have hdom_re :
      (∑ r : UntestedIdx N, ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
        ∑ g : Bool,
          ((((if xor g (xp.2 r) then (-1 : ℂ) else 1) •
            asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r g) *
            pureState ψ0Split).trace.re) ≤
      (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) * B := by
    have hle1 :
        (∑ r : UntestedIdx N, ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
          ∑ g : Bool,
            ((((if xor g (xp.2 r) then (-1 : ℂ) else 1) •
              asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r g) *
              pureState ψ0Split).trace.re) ≤
        ∑ sr : TestSubset N × UntestedIdx N,
          ((D sr ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) * pureState ψ0Split).trace.re := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_le_sum fun S_sub _ => Finset.sum_le_sum fun r _ => ?_
      have hsub1 : (∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            ((((if xor g (xp.2 r) then (-1 : ℂ) else 1) •
              asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r g) *
              pureState ψ0Split).trace.re) ≤
          ∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            ((D (S_sub, r) ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re := by
        refine Finset.sum_le_sum fun xp _ => Finset.sum_le_sum fun g _ => ?_
        have hpsd : ((D (S_sub, r) - (if xor g (xp.2 r) then (-1 : ℂ) else 1) •
              asrPassAndSite S_sub r xp.1 asrZXOp) ⊗ₖ F S_sub xp r g).PosSemidef :=
          (hD_dom (S_sub, r) xp.1 (xor g (xp.2 r))).kronecker (hF_psd S_sub xp r g)
        have hnn := trace_mul_posSemidef_re_nonneg hpsd (posSemidef_pureState ψ0Split)
        rw [hsub_kron, Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
        linarith
      have hsumD :
          (∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
            ((D (S_sub, r) ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re) =
          ((D (S_sub, r) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) * pureState ψ0Split).trace.re := by
        have hc : (∑ xp : TestAnn N × (UntestedIdx N → Bool), ∑ g : Bool,
              ((D (S_sub, r) ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace) =
            ((D (S_sub, r) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) * pureState ψ0Split).trace := by
          simp_rw [Fintype.sum_bool, ← trace_add, ← Matrix.add_mul, ← Matrix.kronecker_add]
          rw [← trace_sum, ← Finset.sum_mul, ← hF_sum S_sub r]
          congr 2
          ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
          simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.add_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun xp _ => by ring
        rw [← hc, Complex.re_sum]
        refine Finset.sum_congr rfl fun xp _ => (Complex.re_sum _ _).symm
      exact le_trans hsub1 (le_of_eq hsumD)
    have hsum_all : (∑ sr : TestSubset N × UntestedIdx N,
          ((D sr ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) * pureState ψ0Split).trace.re) =
        (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
          pureState ψ0Split).trace.re := by
      have hc : (∑ sr : TestSubset N × UntestedIdx N,
            ((D sr ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) * pureState ψ0Split).trace) =
          (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
            pureState ψ0Split).trace := by
        rw [← trace_sum, ← Finset.sum_mul]
        congr 2
        ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
        simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
      rw [← hc, Complex.re_sum]
    rw [hsum_all] at hle1
    have hnn2 := trace_mul_posSemidef_re_nonneg
      (hD_avg_le.kronecker (PosSemidef.one (n := MB2))) (posSemidef_pureState ψ0Split)
    rw [hsub_kron, Matrix.smul_kronecker, Matrix.smul_kronecker, one_kronecker_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_smul,
      htr1, smul_eq_mul, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re,
      Complex.re_ofReal_mul] at hnn2
    have hc_pos : (0 : ℝ) < (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
      exact_mod_cast card_testSubset_prod_pos N hN
    have hle2 : (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
          pureState ψ0Split).trace.re ≤ (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) * B := by
      have hleB : (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ *
          (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
            pureState ψ0Split).trace.re ≤ B := by linarith
      have hmul := mul_le_mul_of_nonneg_left hleB (le_of_lt hc_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul] at hmul
    linarith
  rw [asrParallelBobSuccessProb_eq]
  simp_rw [hinst_eval, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hS_pos : (0 : ℝ) < (Fintype.card (TestSubset N) : ℝ) := by
    exact_mod_cast card_testSubset_pos N
  have hR_pos : (0 : ℝ) < (Fintype.card (UntestedIdx N) : ℝ) := by
    rw [Fintype.card_fin]; exact_mod_cast (sub_sqrt_pos_iff N).mpr hN
  have hcard_prod : (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) =
      (Fintype.card (TestSubset N) : ℝ) * (Fintype.card (UntestedIdx N) : ℝ) := by
    rw [Fintype.card_prod]; push_cast; rfl
  have hpass_sum :
      (∑ r : UntestedIdx N, ∑ S_sub : TestSubset N, ∑ xp : TestAnn N × (UntestedIdx N → Bool),
        ∑ g : Bool,
          ((asrTestPassProj S_sub xp.1 ⊗ₖ F S_sub xp r g) * pureState ψ0Split).trace.re) ≤
      (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
    calc _ ≤ ∑ _r : UntestedIdx N, (Fintype.card (TestSubset N) : ℝ) :=
          Finset.sum_le_sum fun r _ => hpass_le r
      _ = (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_prod]; ring
  calc (Fintype.card (UntestedIdx N) : ℝ)⁻¹ * ((2 * (Fintype.card (TestSubset N) : ℝ))⁻¹ * _)
      ≤ (Fintype.card (UntestedIdx N) : ℝ)⁻¹ *
          ((2 * (Fintype.card (TestSubset N) : ℝ))⁻¹ *
            ((Fintype.card (TestSubset N × UntestedIdx N) : ℝ) +
             (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) * B)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hpass_sum hdom_re)
          (by positivity)) (by positivity)
    _ = 1 / 2 + B / 2 := by
        rw [hcard_prod]
        field_simp
    _ = 3 / 4 + (3 / 2) * (Real.sqrt ε + ε) +
        2 * (1 - ε / 2) ^ k + 2 * (1 - ε ^ 2) ^ k := by
      dsimp only [B, k]; rw [asrDiagBound_eq]; ring

end Papers.arxiv_2507_04015
