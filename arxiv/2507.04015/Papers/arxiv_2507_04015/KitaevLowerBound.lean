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

public import Papers.arxiv_2507_04015.ProtocolRedCF
public import Papers.arxiv_2507_04015.ProtocolRedCFAlice

/-!
# Lemma 1.8 Part 2 and Theorem 1.9: Unconditional Lower Bound on Quantum ROT

Completes the security analysis of Protocol 5 (`redRabinToCF`) for cheating Bob and combines
Lemma 1.8 with Kitaev's coin-flipping lower bound (`kitaev_lower_bound`) to prove the unconditional
lower bound on quantum Rabin oblivious transfer (`main.tex:575-601, 859-864`).

## Main results

* `redRabinToCF_bobCheatingProb`: Lemma 1.8 Part 2 (`P_{B,0} = P_B^*`).
* `redRabinToCF_security`: Lemma 1.8 (`lemma:LB`, `P_{A,0} = 1/2 + (1/2) P_A^*`, `P_{B,0} = P_B^*`).
* `rotGamma_ge_lower_bound`: Theorem 1.9 (`thm:LB`, `γ ≥ (2/3)(√7 - 1)` for every complete ROT).
* `lower_bound_gt_1097` and `lower_bound_gt_one`: `(2/3)(√7 - 1) > 1.097 > 1`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Auxiliary Helpers for Cheating Bob in Protocol 5 -/

private noncomputable def redInitA (P : ROTProtocol) : EuclideanSpace ℂ (RedCFA P) :=
  prodState P.initA (basisKet (none, false))

private noncomputable def redInitM (P : ROTProtocol) : EuclideanSpace ℂ (RedCFM P) :=
  prodState (prodState P.initM (basisKet false)) (basisKet (false, none))

private theorem redInitM_norm (P : ROTProtocol) : ‖redInitM P‖ = 1 := by
  simp only [redInitM, norm_prodState, P.initM_norm, norm_basisKet, mul_one]

private theorem expand_redCFB_sum {P : ROTProtocol} {B' : Type} [Fintype B']
    (F : RedCFA P × (RedCFM P × B') → ℝ) :
    (∑ p : RedCFA P × (RedCFM P × B'), F p) =
    ∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
      ∑ m_ag : Bool × Option Bool, ∑ b' : B',
      F ((a, (g, a_b)), (((m, m_b), m_ag), b')) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a_b _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]

private theorem applyMat_liftB_one_apply {A M B : Type} [Fintype A] [DecidableEq A]
    [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftB (1 : Matrix (M × B) (M × B) ℂ)) ψ).ofLp (a, (m, b)) = ψ.ofLp (a, (m, b)) := by
  rw [applyMat_liftB_apply]
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro m' _ hne
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem jointProb_basis_right_map {A M B OutA OutB : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    [Fintype OutA] [Fintype OutB] [DecidableEq OutB]
    (measA : POVM OutA A) (f : B → OutB)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) (b : OutB) :
    jointProb (M := M) measA ((POVM.basis (ι := B)).map f) ψ a b =
      ∑ m : M, ∑ b₂ : B,
        if f b₂ = b then
          (∑ a₁ : A, ∑ a₂ : A, measA.effect a a₂ a₁ *
            (ψ.ofLp (a₁, m, b₂) * star (ψ.ofLp (a₂, m, b₂)))).re
        else 0 := by
  rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  conv_lhs =>
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, povm_basis_map_effect, pureState_apply, Complex.re_sum]
  have hcol : ∀ a₂ : A, ∀ m₂ : M, ∀ b₂ : B, ∀ a₁ : A,
      (∑ m₁ : M, ∑ b₁ : B,
        (measA.effect a a₂ a₁ * ((if m₂ = m₁ then (1 : ℂ) else 0) *
          (if b₂ = b₁ ∧ f b₂ = b then 1 else 0)) *
        (ψ.ofLp (a₁, m₁, b₁) * star (ψ.ofLp (a₂, m₂, b₂)))).re) =
      if f b₂ = b then
        (measA.effect a a₂ a₁ * (ψ.ofLp (a₁, m₂, b₂) * star (ψ.ofLp (a₂, m₂, b₂)))).re
      else 0 := by
    intro a₂ m₂ b₂ a₁
    rw [Finset.sum_eq_single m₂]
    · rw [Finset.sum_eq_single b₂]
      · by_cases hb : f b₂ = b <;> simp [hb]
      · intro x _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hne
      refine Finset.sum_eq_zero fun b₁ _ => ?_
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_lhs =>
    arg 2; ext a₂; arg 2; ext m₂; arg 2; ext b₂; arg 2; ext a₁
    rw [hcol a₂ m₂ b₂ a₁]
  symm
  have hstep : ∀ m₂ : M, ∀ b₂ : B,
      (if f b₂ = b then
        (∑ a₁ : A, ∑ a₂ : A, measA.effect a a₂ a₁ *
          (ψ.ofLp (a₁, m₂, b₂) * star (ψ.ofLp (a₂, m₂, b₂)))).re
       else 0) =
      ∑ a₂ : A, ∑ a₁ : A,
        if f b₂ = b then
          (measA.effect a a₂ a₁ * (ψ.ofLp (a₁, m₂, b₂) * star (ψ.ofLp (a₂, m₂, b₂)))).re
        else 0 := by
    intro m₂ b₂
    by_cases hb : f b₂ = b
    · simp only [hb, ↓reduceIte, Complex.re_sum]; rw [Finset.sum_comm]
    · simp [hb]
  simp_rw [hstep]
  let e : (M × B × A × A) ≃ (A × M × B × A) :=
    { toFun := fun ⟨m₂, b₂, a₂, a₁⟩ => ⟨a₂, m₂, b₂, a₁⟩
      invFun := fun ⟨a₂, m₂, b₂, a₁⟩ => ⟨m₂, b₂, a₂, a₁⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
    e.sum_comp (fun q =>
      if f q.2.2.1 = b then
        (measA.effect a q.1 q.2.2.2 *
          (ψ.ofLp (q.2.2.2, q.2.1, q.2.2.1) * star (ψ.ofLp (q.1, q.2.1, q.2.2.1)))).re
      else 0)

private theorem jointProb_prodState_re {A M B OutA OutB : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψA : EuclideanSpace ℂ A) (ψM : EuclideanSpace ℂ M) (ψB : EuclideanSpace ℂ B)
    (hM : ‖ψM‖ = 1) (a : OutA) (b : OutB) :
    jointProb (M := M) measA measB (prodState ψA (prodState ψM ψB)) a b =
      (measA.effect a * pureState ψA).trace.re * (measB.effect b * pureState ψB).trace.re := by
  rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  have hfac : ((measA.effect a ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b)) *
        pureState (prodState ψA (prodState ψM ψB))).trace =
      (measA.effect a * pureState ψA).trace *
      ((1 : Matrix M M ℂ) * pureState ψM).trace *
      (measB.effect b * pureState ψB).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, pureState_apply, prodState_apply, star_mul]
    have h1 : ∀ (a₁ a₂ : A) (m₁ m₂ : M) (b₁ b₂ : B),
        measA.effect a a₁ a₂ * ((1 : Matrix M M ℂ) m₁ m₂ * measB.effect b b₁ b₂) *
          (ψA.ofLp a₂ * (ψM.ofLp m₂ * ψB.ofLp b₂) *
            (star (ψB.ofLp b₁) * star (ψM.ofLp m₁) * star (ψA.ofLp a₁))) =
        (measA.effect a a₁ a₂ * (ψA.ofLp a₂ * star (ψA.ofLp a₁))) *
        ((1 : Matrix M M ℂ) m₁ m₂ * (ψM.ofLp m₂ * star (ψM.ofLp m₁))) *
        (measB.effect b b₁ b₂ * (ψB.ofLp b₂ * star (ψB.ofLp b₁))) :=
      fun _ _ _ _ _ _ => by ring
    simp_rw [h1]
    have hpull3 : ∀ (fA : A → A → ℂ) (fM : M → M → ℂ) (fB : B → B → ℂ),
        (∑ a₁ : A, ∑ m₁ : M, ∑ b₁ : B, ∑ a₂ : A, ∑ m₂ : M, ∑ b₂ : B,
          fA a₁ a₂ * fM m₁ m₂ * fB b₁ b₂) =
        (∑ a₁ : A, ∑ a₂ : A, fA a₁ a₂) *
        (∑ m₁ : M, ∑ m₂ : M, fM m₁ m₂) *
        (∑ b₁ : B, ∑ b₂ : B, fB b₁ b₂) := by
      intro fA fM fB
      have hinner : ∀ a₁ m₁ b₁,
          (∑ a₂ : A, ∑ m₂ : M, ∑ b₂ : B, fA a₁ a₂ * fM m₁ m₂ * fB b₁ b₂) =
          (∑ a₂ : A, fA a₁ a₂) * (∑ m₂ : M, fM m₁ m₂) * (∑ b₂ : B, fB b₁ b₂) := by
        intro a₁ m₁ b₁
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact hpull3
      (fun a₁ a₂ => measA.effect a a₁ a₂ * (ψA.ofLp a₂ * star (ψA.ofLp a₁)))
      (fun m₁ m₂ => (1 : Matrix M M ℂ) m₁ m₂ * (ψM.ofLp m₂ * star (ψM.ofLp m₁)))
      (fun b₁ b₂ => measB.effect b b₁ b₂ * (ψB.ofLp b₂ * star (ψB.ofLp b₁)))
  have hMtr : ((1 : Matrix M M ℂ) * pureState ψM).trace = 1 := by
    rw [Matrix.one_mul, trace_pureState, hM]; norm_num
  have hImZero : ∀ {H : Type} [Fintype H] [DecidableEq H] (E : Matrix H H ℂ)
      (hE : E.IsHermitian) (φ : EuclideanSpace ℂ H), (E * pureState φ).trace.im = 0 := by
    intro H _ _ E hE φ
    have hconj : star (E * pureState φ).trace = (E * pureState φ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.eq,
        (posSemidef_pureState φ).1.eq, trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp hconj
  have hAim : (measA.effect a * pureState ψA).trace.im = 0 :=
    hImZero _ (measA.posSemidef a).1 ψA
  have hBim : (measB.effect b * pureState ψB).trace.im = 0 :=
    hImZero _ (measB.posSemidef b).1 ψB
  rw [hfac, hMtr, mul_one, Complex.mul_re, hAim, hBim]; ring

private noncomputable def redCFBobStateAfterB (P : ROTProtocol)
    (T : CheatingBob (redRabinToCF P) Unit)
    (uB_T : Fin (P.rounds + 2) →
      Matrix (RedCFM P × Fin (T.ancDim + 1)) (RedCFM P × Fin (T.ancDim + 1)) ℂ) :
    EuclideanSpace ℂ (RedCFA P × (RedCFM P × Fin (T.ancDim + 1))) :=
  runRounds (P.rounds + 1)
    (fun i => redUnitaryA P ⟨i.1, by omega⟩) (fun i => uB_T ⟨i.1, by omega⟩)
    (prodState (redInitA P) (prodState (redInitM P) T.initB))

private theorem redRabinToCF_bob_marg_formula (P : ROTProtocol)
    (T : CheatingBob (redRabinToCF P) Unit)
    (uB_T : Fin (P.rounds + 2) →
      Matrix (RedCFM P × Fin (T.ancDim + 1)) (RedCFM P × Fin (T.ancDim + 1)) ℂ)
    (huB : uB_T = T.unitaryB) :
    (redRabinToCF P).bobCheatAliceMarg T (some false) =
      ∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
        ∑ m_ag : Bool × Option Bool, ∑ b' : Fin (T.ancDim + 1),
        if xor (assertBit g) (xor a_b m_b) = false then
          ‖(redCFBobStateAfterB P T uB_T).ofLp
              ((a, (g, a_b)), (((m, m_b), m_ag), b'))‖ ^ 2
        else 0 := by
  let B' := Fin (T.ancDim + 1)
  let ψ_init : EuclideanSpace ℂ (RedCFA P × (RedCFM P × B')) :=
    prodState (redInitA P) (prodState (redInitM P) T.initB)
  let ψ_afterB := redCFBobStateAfterB P T uB_T
  have huB_T_mem : ∀ k, uB_T k ∈ unitaryGroup (RedCFM P × B') ℂ := huB ▸ T.unitaryB_mem
  rw [(redRabinToCF P).bobCheatAliceMarg_eq]
  simp_rw [(redRabinToCF P).bobCheatProb_eq]
  rw [sum_jointProb_right (redRabinToCF P).measA T.measB ((redRabinToCF P).bobCheatState T)
    (some false)]
  have hst : (redRabinToCF P).bobCheatState T =
      applyMat (liftB (uB_T (Fin.last (P.rounds + 1))))
        (applyMat (liftA (redUnitaryA P (Fin.last (P.rounds + 1)))) ψ_afterB) := by
    rw [(redRabinToCF P).bobCheatState_eq]
    have h1 := runRounds_succ (P.rounds + 1) (redUnitaryA P) uB_T ψ_init
    subst huB
    exact h1
  rw [hst]
  change (((POVM.basis (ι := RedCFA P)).map redCFAliceOut).effect (some false) *
    partialTraceRight (pureState
      (applyMat (liftB (uB_T (Fin.last (P.rounds + 1))))
        (applyMat (liftA (redUnitaryA P (Fin.last (P.rounds + 1)))) ψ_afterB)))).trace.re = _
  rw [partialTraceRight_applyMat_liftB _ (huB_T_mem _)]
  have h1 := sum_jointProb_right (M := RedCFM P)
    ((POVM.basis (ι := RedCFA P)).map redCFAliceOut) (POVM.const () : POVM Unit B')
    (applyMat (liftA (redUnitaryA P (Fin.last (P.rounds + 1)))) ψ_afterB) (some false)
  rw [Fintype.sum_unique] at h1
  rw [← h1, povm_const_eq_basis_map B', jointProb_basis_map, expand_redCFB_sum]
  simp only [and_true]
  have hUA2 : redUnitaryA P (Fin.last (P.rounds + 1)) = permUnitary (redPermA2 P) := by
    simp [redUnitaryA_eq, Fin.last]
  rw [hUA2]
  simp_rw [applyMat_liftA_permUnitary_apply]
  have hsA : ∀ a g a_b m m_b m_ag,
      (redPermA2 P).symm ((a, (g, a_b)), ((m, m_b), m_ag)) =
      ((a, (g, xor a_b m_b)), ((m, m_b), pairPerm (assertBit g, g) m_ag)) :=
    fun _ _ _ _ _ _ => rfl
  simp_rw [hsA]
  have hperm : ∀ a g m m_b b',
      (∑ a_b : Bool, ∑ m_ag : Bool × Option Bool,
        if redCFAliceOut (P := P) (a, (g, a_b)) = some false then
          ‖ψ_afterB.ofLp ((a, (g, xor a_b m_b)),
            (((m, m_b), pairPerm (assertBit g, g) m_ag), b'))‖ ^ 2
        else 0) =
      ∑ a_b : Bool, ∑ m_ag : Bool × Option Bool,
        if xor (assertBit g) (xor a_b m_b) = false then
          ‖ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b'))‖ ^ 2
        else 0 := by
    intro a g m m_b b'
    let e1 : Bool ≃ Bool :=
      { toFun := fun x => xor x m_b
        invFun := fun x => xor x m_b
        left_inv := fun x => by cases x <;> cases m_b <;> rfl
        right_inv := fun x => by cases x <;> cases m_b <;> rfl }
    rw [← e1.sum_comp]
    refine Finset.sum_congr rfl fun a_b _ => ?_
    rw [← Equiv.sum_comp (pairPerm (assertBit g, g))]
    refine Finset.sum_congr rfl fun m_ag _ => ?_
    have hx1 : xor (xor a_b m_b) m_b = a_b := by cases a_b <;> cases m_b <;> rfl
    have hx2 : pairPerm (assertBit g, g) (pairPerm (assertBit g, g) m_ag) = m_ag :=
      pairPerm_involutive _ _
    simp only [e1, Equiv.coe_fn_mk, redCFAliceOut_apply, Option.some.injEq]
    rw [hx1, hx2]
  have hswap : ∀ {X : Type} [Fintype X]
      (F : P.A → Option Bool → Bool → P.M → Bool → X → B' → ℝ),
      (∑ a, ∑ g, ∑ a_b, ∑ m, ∑ m_b, ∑ m_ag, ∑ b', F a g a_b m m_b m_ag b') =
      ∑ a, ∑ g, ∑ m, ∑ m_b, ∑ b', ∑ a_b, ∑ m_ag, F a g a_b m m_b m_ag b' := by
    intro X _ F
    let eL : (P.A × Option Bool × Bool × P.M × Bool × X × B') ≃
        (P.A × Option Bool × P.M × Bool × B' × Bool × X) :=
      { toFun := fun ⟨a, g, a_b, m, m_b, m_ag, b'⟩ => ⟨a, g, m, m_b, b', a_b, m_ag⟩
        invFun := fun ⟨a, g, m, m_b, b', a_b, m_ag⟩ => ⟨a, g, a_b, m, m_b, m_ag, b'⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.sum_prod_type, eL, Equiv.coe_fn_mk] using
      eL.sum_comp (fun q => F q.1 q.2.1 q.2.2.2.2.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.2 q.2.2.2.2.1)
  rw [hswap (X := Bool × Option Bool), hswap (X := Bool × Option Bool)]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m_b _ =>
      Finset.sum_congr rfl fun b' _ => hperm a g m m_b b'

/-! ### Lemma 1.8 Part 2: Cheating Bob in Protocol 5 (`main.tex:575-583, 859-864`) -/

private theorem redRabinToCF_bobCheatingProb_le_zero (P : ROTProtocol) (hR0 : P.rounds = 0)
    (T : CheatingBob (redRabinToCF P) Unit) :
    (redRabinToCF P).bobCheatAliceMarg T (some false) ≤ rotBobCheatingProb P := by
  let B' := Fin (T.ancDim + 1)
  let uB_T : Fin (P.rounds + 2) → Matrix (RedCFM P × B') (RedCFM P × B') ℂ := T.unitaryB
  have huB_T_mem : ∀ k, uB_T k ∈ unitaryGroup (RedCFM P × B') ℂ := T.unitaryB_mem
  let ψ_init := prodState (redInitA P) (prodState (redInitM P) T.initB)
  let ψ_afterB := redCFBobStateAfterB P T uB_T
  have hmarg : (redRabinToCF P).bobCheatAliceMarg T (some false) =
      ∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
        ∑ m_ag : Bool × Option Bool, ∑ b' : B',
        if xor (assertBit g) (xor a_b m_b) = false then
          ‖ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b'))‖ ^ 2
        else 0 := redRabinToCF_bob_marg_formula P T uB_T rfl
  let B'' := RedCFM P × B'
  let initB₀ : EuclideanSpace ℂ B'' :=
    applyMat (uB_T ⟨0, by omega⟩) (prodState (redInitM P) T.initB)
  have hinitB₀_norm : ‖initB₀‖ = 1 := by
    dsimp only [initB₀]
    rw [norm_applyMat (huB_T_mem _), norm_prodState, redInitM_norm, T.initB_norm, mul_one]
  let uB₀ : Fin P.rounds → Matrix (P.M × B'') (P.M × B'') ℂ := fun k => absurd k.2 (by omega)
  have huB₀_mem : ∀ k, uB₀ k ∈ unitaryGroup (P.M × B'') ℂ := fun k => absurd k.2 (by omega)
  let measB₀ : POVM Bool B'' := (POVM.basis (ι := B'')).map (fun p => p.1.1.2)
  let T₀ := CheatingBob.ofFintype P B'' initB₀ hinitB₀_norm uB₀ huB₀_mem measB₀
  have hT0_eq : (redRabinToCF P).bobCheatAliceMarg T (some false) = rotBobSuccessProb P T₀ := by
    have hψB : ∀ a g a_b m m_b m_ag b',
        ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b')) =
        if a_b = false then
          (∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) * P.initA.ofLp a') *
            initB₀.ofLp (((m, m_b), m_ag), b')
        else 0 := by
      intro a g a_b m m_b m_ag b'
      dsimp only [ψ_afterB, redCFBobStateAfterB]
      have h1 : P.rounds + 1 = 1 := by omega
      rw [runRounds_cast h1, runRounds_succ, runRounds_zero]
      have hUA : redUnitaryA P ⟨0, by omega⟩ =
          embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none) := by
        simp only [redUnitaryA_eq, hR0, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte]
      simp only [Fin.val_cast, Fin.val_last]
      rw [hUA, applyMat_liftB_apply]
      have hA : ∀ (m₁ : RedCFM P) (b₁ : B'),
          (applyMat (liftA (embedUnitary (redEquivADil P)
            (povmDilationUnitary P.measA none))) ψ_init).ofLp ((a, (g, a_b)), (m₁, b₁)) =
          (if a_b = false then
            ∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) * P.initA.ofLp a'
           else 0) * (prodState (redInitM P) T.initB).ofLp (m₁, b₁) := by
        intro m₁ b₁
        rw [applyMat_liftA_embedUnitary]
        simp only [redEquivADil_apply, redEquivADil_symm_apply,
          Fintype.sum_prod_type,
          ψ_init, redInitA, prodState_apply, basisKet_apply]
        cases a_b with
        | false =>
          simp only [↓reduceIte]
          have hg : ∀ a' : P.A,
              (∑ g' : Option Bool,
                povmDilationUnitary P.measA none (a, g) (a', g') *
                  (P.initA.ofLp a' * (if (g', false) = (none, false) then 1 else 0) *
                    ((redInitM P).ofLp m₁ * T.initB.ofLp b₁))) =
              povmDilationUnitary P.measA none (a, g) (a', none) * P.initA.ofLp a' *
                ((redInitM P).ofLp m₁ * T.initB.ofLp b₁) := by
            intro a'
            rw [Finset.sum_eq_single none]
            · simp only [↓reduceIte, mul_one]; ring
            · intro x _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hg, ← Finset.sum_mul]
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun g' _ => by simp
      dsimp only [ψ_init] at hA
      simp_rw [hA]
      by_cases hab : a_b = false
      · simp only [hab, ↓reduceIte]
        conv_rhs =>
          rw [show initB₀.ofLp (((m, m_b), m_ag), b') =
            ∑ m₁ : RedCFM P, ∑ b₁ : B',
              uB_T ⟨0, by omega⟩ (((m, m_b), m_ag), b') (m₁, b₁) *
                (prodState (redInitM P) T.initB).ofLp (m₁, b₁) by
              simp only [initB₀, applyMat_apply, mulVec, dotProduct]
              exact Fintype.sum_prod_type _]
          rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ => by ring
      · simp [hab]
    rw [hmarg]
    simp_rw [hψB]
    have hexpB'' : ∀ F : B'' → ℝ,
        (∑ p : B'', F p) =
        ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          F (((m, m_b), m_ag), b') := fun F => by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hLHS : (∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
          ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          if xor (assertBit g) (xor a_b m_b) = false then
            ‖if a_b = false then
              (∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) * P.initA.ofLp a') *
                initB₀.ofLp (((m, m_b), m_ag), b') else 0‖ ^ 2
          else 0) =
        ∑ g : Option Bool,
          (P.measA.effect g * pureState P.initA).trace.re *
          (∑ p : B'', if p.1.1.2 = assertBit g then ‖initB₀.ofLp p‖ ^ 2 else 0) := by
      have hab : ∀ a g,
          (∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ b' : B',
            if xor (assertBit g) (xor a_b m_b) = false then
              ‖if a_b = false then
                (∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
                  P.initA.ofLp a') * initB₀.ofLp (((m, m_b), m_ag), b') else 0‖ ^ 2
            else 0) =
          ‖∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) * P.initA.ofLp a'‖ ^ 2 *
            (∑ p : B'', if p.1.1.2 = assertBit g then ‖initB₀.ofLp p‖ ^ 2 else 0) := by
        intro a g
        rw [Finset.sum_eq_single false]
        · simp only [↓reduceIte, Bool.false_xor]
          have hxor : ∀ m_b : Bool, xor (assertBit g) m_b = false ↔ m_b = assertBit g := by
            intro m_b; cases assertBit g <;> cases m_b <;> decide
          rw [hexpB'', Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m_b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m_ag _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => ?_
          by_cases hm : m_b = assertBit g
          · simp [hm, mul_pow]
          · simp [hm, mt (hxor m_b).mp hm]
        · intro x _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hab]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_mul, sum_povmDilation_norm_sq]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
        Complex.re_sum]
      rw [Finset.sum_comm]
    rw [hLHS, rotBobSuccessProb_eq]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show T₀ = CheatingBob.ofFintype P B'' initB₀ hinitB₀_norm uB₀ huB₀_mem measB₀ from rfl,
      P.bobCheatProb_ofFintype]
    have hst : runRounds P.rounds P.unitaryA uB₀ (prodState P.initA (prodState P.initM initB₀)) =
        prodState P.initA (prodState P.initM initB₀) := by
      rw [runRounds_cast hR0, runRounds_zero]
    rw [hst, jointProb_prodState_re P.measA measB₀ P.initA P.initM initB₀ P.initM_norm]
    congr 1
    symm
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, measB₀, povm_basis_map_effect,
      pureState_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · by_cases hp : p.1.1.2 = assertBit g
      · simp only [hp, and_self, ↓reduceIte, one_mul, Complex.star_def, Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · simp [hp]
    · intro q _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hT0_eq ▸ rotBobSuccessProb_le_cheatingProb P T₀

private theorem redRabinToCF_bobCheatingProb_le_pos (P : ROTProtocol) (hRpos : 0 < P.rounds)
    (T : CheatingBob (redRabinToCF P) Unit) :
    (redRabinToCF P).bobCheatAliceMarg T (some false) ≤ rotBobCheatingProb P := by
  let B' := Fin (T.ancDim + 1)
  let M_ext := Bool × (Bool × Option Bool)
  let uB_T : Fin (P.rounds + 2) → Matrix (RedCFM P × B') (RedCFM P × B') ℂ := T.unitaryB
  have huB_T_mem : ∀ k, uB_T k ∈ unitaryGroup (RedCFM P × B') ℂ := T.unitaryB_mem
  let ψ_init := prodState (redInitA P) (prodState (redInitM P) T.initB)
  let ψ_afterB := redCFBobStateAfterB P T uB_T
  have hmarg : (redRabinToCF P).bobCheatAliceMarg T (some false) =
      ∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
        ∑ m_ag : Bool × Option Bool, ∑ b' : B',
        if xor (assertBit g) (xor a_b m_b) = false then
          ‖ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b'))‖ ^ 2
        else 0 := redRabinToCF_bob_marg_formula P T uB_T rfl
  let B'' := M_ext × (B' × P.M)
  let initB₀ : EuclideanSpace ℂ B'' :=
    prodState (basisKet (false, (false, none))) (prodState T.initB P.initM)
  have hinitB₀_norm : ‖initB₀‖ = 1 := by
    rw [norm_prodState, norm_prodState, norm_basisKet, T.initB_norm, P.initM_norm,
      mul_one, mul_one]
  let eMB : (P.M × B'') ≃ (RedCFM P × B') × P.M :=
    { toFun := fun ⟨m, ⟨⟨m_b, m_ag⟩, ⟨b', m_t⟩⟩⟩ => ⟨⟨⟨⟨m, m_b⟩, m_ag⟩, b'⟩, m_t⟩
      invFun := fun ⟨⟨⟨⟨m, m_b⟩, m_ag⟩, b'⟩, m_t⟩ => ⟨m, ⟨⟨m_b, m_ag⟩, ⟨b', m_t⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eSwap : Equiv.Perm (P.M × B'') :=
    { toFun := fun ⟨m, ⟨m_ext, ⟨b', m_t⟩⟩⟩ => ⟨m_t, ⟨m_ext, ⟨b', m⟩⟩⟩
      invFun := fun ⟨m, ⟨m_ext, ⟨b', m_t⟩⟩⟩ => ⟨m_t, ⟨m_ext, ⟨b', m⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ePost : (P.M × B'') ≃ (RedCFM P × B') × P.M :=
    { toFun := fun ⟨m_fresh, ⟨⟨m_b, m_ag⟩, ⟨b', m_saved⟩⟩⟩ =>
        ⟨⟨⟨⟨m_saved, m_b⟩, m_ag⟩, b'⟩, m_fresh⟩
      invFun := fun ⟨⟨⟨⟨m_saved, m_b⟩, m_ag⟩, b'⟩, m_fresh⟩ =>
        ⟨m_fresh, ⟨⟨m_b, m_ag⟩, ⟨b', m_saved⟩⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let uB₀ : Fin P.rounds → Matrix (P.M × B'') (P.M × B'') ℂ := fun k =>
    if k.1 + 1 = P.rounds then
      embedUnitary ePost (uB_T ⟨P.rounds, by omega⟩) *
        permUnitary eSwap * embedUnitary eMB (uB_T ⟨k.1, by omega⟩)
    else
      embedUnitary eMB (uB_T ⟨k.1, by omega⟩)
  have huB₀_mem : ∀ k, uB₀ k ∈ unitaryGroup (P.M × B'') ℂ := fun k => by
    dsimp only [uB₀]; split_ifs
    · exact mul_mem (mul_mem (embedUnitary_mem_unitaryGroup _ (huB_T_mem _))
        (permUnitary_mem_unitaryGroup _))
        (embedUnitary_mem_unitaryGroup _ (huB_T_mem _))
    · exact embedUnitary_mem_unitaryGroup _ (huB_T_mem _)
  let measB₀ : POVM Bool B'' := (POVM.basis (ι := B'')).map (fun p => p.1.1)
  let T₀ := CheatingBob.ofFintype P B'' initB₀ hinitB₀_norm uB₀ huB₀_mem measB₀
  let ψ_pre : EuclideanSpace ℂ (P.A × (P.M × B'')) :=
    runRounds P.rounds P.unitaryA uB₀ (prodState P.initA (prodState P.initM initB₀))
  let ψ_T_sub := runRounds P.rounds
    (fun i => redUnitaryA P ⟨i.1, by omega⟩) (fun i => uB_T ⟨i.1, by omega⟩) ψ_init
  let ψ_T_mid : EuclideanSpace ℂ (P.A × (P.M × B'')) :=
    applyMat (liftB (embedUnitary eMB (uB_T ⟨P.rounds - 1, by omega⟩)))
      (applyMat (liftA (P.unitaryA ⟨P.rounds - 1, Nat.sub_lt hRpos Nat.one_pos⟩))
        (runRounds (P.rounds - 1) (fun i => P.unitaryA ⟨i.1, by omega⟩)
          (fun i => uB₀ ⟨i.1, by omega⟩) (prodState P.initA (prodState P.initM initB₀))))
  have hrun_lt : ∀ (k : ℕ) (hk : k < P.rounds),
      ∀ (a : P.A) (g : Option Bool) (a_b : Bool) (m : P.M) (m_b : Bool)
        (m_ag : Bool × Option Bool) (b' : B') (m_t : P.M),
        (runRounds k (fun i => redUnitaryA P ⟨i.1, by omega⟩) (fun i => uB_T ⟨i.1, by omega⟩)
          ψ_init).ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b')) * P.initM.ofLp m_t =
        (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩) (fun i => uB₀ ⟨i.1, by omega⟩)
          (prodState P.initA (prodState P.initM initB₀))).ofLp
            (a, m, ((m_b, m_ag), (b', m_t))) *
          (if g = none ∧ a_b = false then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _ a g a_b m m_b m_ag b' m_t
      rw [runRounds_zero, runRounds_zero]
      simp only [ψ_init, redInitA, redInitM, initB₀, prodState_apply, basisKet_apply, M_ext]
      cases m_b <;> by_cases hg : g = none <;> cases a_b <;>
        by_cases hmag : m_ag = (false, none) <;> simp [hg, hmag]
      ring
    | succ k ih =>
      intro hk a g a_b m m_b m_ag b' m_t
      have hklt : k < P.rounds := Nat.lt_of_succ_lt hk
      have hprev := ih hklt
      rw [runRounds_succ, runRounds_succ]
      simp only [Fin.val_last, Fin.val_castSucc]
      have hUA : redUnitaryA P ⟨k, by omega⟩ =
          embedUnitary (redEquivAM P) (P.unitaryA ⟨k, hklt⟩) := by
        simp only [redUnitaryA_eq, hklt, ↓reduceDIte]
      have hUB : uB₀ ⟨k, hklt⟩ = embedUnitary eMB (uB_T ⟨k, by omega⟩) := by
        simp only [uB₀, show ¬ (k + 1 = P.rounds) by omega, ↓reduceIte]
      have hstepA : ∀ (a₁ : P.A) (m₁ : P.M) (m_b₁ : Bool) (m_ag₁ : Bool × Option Bool) (b₁ : B'),
          (applyMat (liftA (redUnitaryA P ⟨k, by omega⟩))
            (runRounds k (fun i => redUnitaryA P ⟨i.1, by omega⟩)
              (fun i => uB_T ⟨i.1, by omega⟩) ψ_init)).ofLp
              ((a₁, (g, a_b)), (((m₁, m_b₁), m_ag₁), b₁)) * P.initM.ofLp m_t =
          (applyMat (liftA (P.unitaryA ⟨k, hklt⟩))
            (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩) (fun i => uB₀ ⟨i.1, by omega⟩)
              (prodState P.initA (prodState P.initM initB₀)))).ofLp
              (a₁, m₁, ((m_b₁, m_ag₁), (b₁, m_t))) *
            (if g = none ∧ a_b = false then 1 else 0) := by
        intro a₁ m₁ m_b₁ m_ag₁ b₁
        rw [hUA, applyMat_liftA_embedUnitary, applyMat_liftA_apply]
        simp only [redEquivAM_apply, redEquivAM_symm_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [mul_assoc, hprev]; ring
      rw [hUB, applyMat_liftB_apply, applyMat_liftB_embedUnitary]
      simp only [eMB, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      have hexp : ∀ (F : RedCFM P × B' → ℂ),
          (∑ x : RedCFM P × B', F x) =
          ∑ m₁ : P.M, ∑ m_b₁ : Bool, ∑ m_ag₁ : Bool × Option Bool, ∑ b₁ : B',
            F (((m₁, m_b₁), m_ag₁), b₁) := fun F => by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hexp]
      conv_lhs =>
        arg 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m_b₁ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m_ag₁ _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [mul_assoc, hstepA]; ring
  have hψ_afterB_eq : ∀ (a : P.A) (g : Option Bool) (a_b : Bool) (m : P.M) (m_b : Bool)
      (m_ag : Bool × Option Bool) (b' : B') (m_fresh : P.M),
      ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b')) * P.initM.ofLp m_fresh =
      if a_b = false then
        ∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
          ψ_pre.ofLp (a', m_fresh, ((m_b, m_ag), (b', m)))
      else 0 := by
    intro a g a_b m m_b m_ag b' m_fresh
    have hsub_eq : ∀ a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ m_t₁,
        ψ_T_sub.ofLp ((a₁, (g₁, a_b₁)), (((m₁, m_b₁), m_ag₁), b₁)) * P.initM.ofLp m_t₁ =
        ψ_T_mid.ofLp (a₁, m₁, ((m_b₁, m_ag₁), (b₁, m_t₁))) *
          (if g₁ = none ∧ a_b₁ = false then 1 else 0) := by
      intro a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ m_t₁
      have hsucc : P.rounds = P.rounds - 1 + 1 := (Nat.sub_add_cancel hRpos).symm
      have hlt : P.rounds - 1 < P.rounds := Nat.sub_lt hRpos Nat.one_pos
      dsimp only [ψ_T_sub, ψ_T_mid]
      rw [runRounds_cast hsucc, runRounds_succ]
      simp only [Fin.val_cast, Fin.val_last, Fin.val_castSucc]
      have hprev := hrun_lt (P.rounds - 1) hlt
      have hUA : redUnitaryA P ⟨P.rounds - 1, by omega⟩ =
          embedUnitary (redEquivAM P) (P.unitaryA ⟨P.rounds - 1, hlt⟩) := by
        simp only [redUnitaryA_eq, hlt, ↓reduceDIte]
      have hstepA : ∀ a₂ m₂ m_b₂ m_ag₂ b₂,
          (applyMat (liftA (redUnitaryA P ⟨P.rounds - 1, by omega⟩))
            (runRounds (P.rounds - 1) (fun i => redUnitaryA P ⟨i.1, by omega⟩)
              (fun i => uB_T ⟨i.1, by omega⟩) ψ_init)).ofLp
              ((a₂, (g₁, a_b₁)), (((m₂, m_b₂), m_ag₂), b₂)) * P.initM.ofLp m_t₁ =
          (applyMat (liftA (P.unitaryA ⟨P.rounds - 1, hlt⟩))
            (runRounds (P.rounds - 1) (fun i => P.unitaryA ⟨i.1, by omega⟩)
              (fun i => uB₀ ⟨i.1, by omega⟩)
              (prodState P.initA (prodState P.initM initB₀)))).ofLp
              (a₂, m₂, ((m_b₂, m_ag₂), (b₂, m_t₁))) *
            (if g₁ = none ∧ a_b₁ = false then 1 else 0) := by
        intro a₂ m₂ m_b₂ m_ag₂ b₂
        rw [hUA, applyMat_liftA_embedUnitary, applyMat_liftA_apply]
        simp only [redEquivAM_apply, redEquivAM_symm_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [mul_assoc, hprev]; ring
      rw [applyMat_liftB_apply, applyMat_liftB_embedUnitary]
      simp only [eMB, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      have hexp : ∀ (F : RedCFM P × B' → ℂ),
          (∑ x : RedCFM P × B', F x) =
          ∑ m' : P.M, ∑ m_b' : Bool, ∑ m_ag' : Bool × Option Bool, ∑ b'₁ : B',
            F (((m', m_b'), m_ag'), b'₁) := fun F => by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [hexp]
      conv_lhs =>
        arg 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m_b' _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m_ag' _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b'₁ _ => ?_
      rw [mul_assoc, hstepA]; ring
    have hpre_eq : ∀ a' : P.A,
        ψ_pre.ofLp (a', m_fresh, ((m_b, m_ag), (b', m))) =
        ∑ m₁ : P.M, ∑ m_b₁ : Bool, ∑ m_ag₁ : Bool × Option Bool, ∑ b₁ : B',
          uB_T ⟨P.rounds, by omega⟩ (((m, m_b), m_ag), b') (((m₁, m_b₁), m_ag₁), b₁) *
            ψ_T_mid.ofLp (a', m₁, ((m_b₁, m_ag₁), (b₁, m_fresh))) := by
      intro a'
      have hsucc : P.rounds = P.rounds - 1 + 1 := (Nat.sub_add_cancel hRpos).symm
      have hlt : P.rounds - 1 < P.rounds := Nat.sub_lt hRpos Nat.one_pos
      have huB_last : uB₀ ⟨P.rounds - 1, hlt⟩ =
          embedUnitary ePost (uB_T ⟨P.rounds, by omega⟩) *
            permUnitary eSwap * embedUnitary eMB (uB_T ⟨P.rounds - 1, by omega⟩) := by
        simp only [uB₀, Nat.sub_add_cancel hRpos, ↓reduceIte]
      have hψp : ψ_pre = applyMat (liftB (embedUnitary ePost (uB_T ⟨P.rounds, by omega⟩)))
          (applyMat (liftB (permUnitary eSwap)) ψ_T_mid) := by
        dsimp only [ψ_pre, ψ_T_mid]
        rw [runRounds_cast hsucc, runRounds_succ]
        have hfl : Fin.cast hsucc.symm (Fin.last (P.rounds - 1)) = ⟨P.rounds - 1, hlt⟩ :=
          Fin.ext (by simp)
        have hfc : ∀ i : Fin (P.rounds - 1),
            Fin.cast hsucc.symm i.castSucc = ⟨i.1, by omega⟩ := fun i => Fin.ext rfl
        simp only [hfl, hfc]
        rw [huB_last, liftB_mul, liftB_mul, applyMat_mul, applyMat_mul]
      rw [hψp, applyMat_liftB_embedUnitary]
      simp only [ePost, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m_b₁ _ =>
        Finset.sum_congr rfl fun m_ag₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
      rw [applyMat_liftB_permUnitary_apply]; rfl
    dsimp only [ψ_afterB, redCFBobStateAfterB]
    rw [runRounds_succ]
    simp only [Fin.val_last, Fin.val_castSucc]
    have hUA : redUnitaryA P ⟨P.rounds, by omega⟩ =
        embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none) := by
      simp [redUnitaryA_eq]
    rw [hUA, applyMat_liftB_apply]
    have hA : ∀ (m₁ : P.M) (m_b₁ : Bool) (m_ag₁ : Bool × Option Bool) (b₁ : B'),
        (applyMat (liftA (embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none)))
          ψ_T_sub).ofLp ((a, (g, a_b)), (((m₁, m_b₁), m_ag₁), b₁)) * P.initM.ofLp m_fresh =
        if a_b = false then
          ∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
            ψ_T_mid.ofLp (a', m₁, ((m_b₁, m_ag₁), (b₁, m_fresh)))
        else 0 := by
      intro m₁ m_b₁ m_ag₁ b₁
      rw [applyMat_liftA_embedUnitary]
      simp only [redEquivADil_apply, redEquivADil_symm_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      have hrew : ∀ a' : P.A,
          (∑ g' : Option Bool,
            povmDilationUnitary P.measA none (a, g) (a', g') *
              ψ_T_sub.ofLp ((a', (g', a_b)), (((m₁, m_b₁), m_ag₁), b₁))) * P.initM.ofLp m_fresh =
          if a_b = false then
            povmDilationUnitary P.measA none (a, g) (a', none) *
              ψ_T_mid.ofLp (a', m₁, ((m_b₁, m_ag₁), (b₁, m_fresh)))
          else 0 := by
        intro a'
        rw [Finset.sum_mul]
        have hterm : ∀ g' : Option Bool,
            povmDilationUnitary P.measA none (a, g) (a', g') *
              ψ_T_sub.ofLp ((a', (g', a_b)), (((m₁, m_b₁), m_ag₁), b₁)) * P.initM.ofLp m_fresh =
            povmDilationUnitary P.measA none (a, g) (a', g') *
              (ψ_T_mid.ofLp (a', m₁, ((m_b₁, m_ag₁), (b₁, m_fresh))) *
                if g' = none ∧ a_b = false then 1 else 0) := fun g' => by
          rw [mul_assoc, hsub_eq]
        simp_rw [hterm]
        by_cases hab : a_b = false
        · simp only [hab, and_true, ↓reduceIte]
          rw [Finset.sum_eq_single none]
          · simp
          · intro x _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp [hab]
      simp_rw [hrew]
      by_cases hab : a_b = false
      · simp [hab]
      · simp [hab]
    conv_lhs => arg 1; rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul]
    have hpush : ∀ m₁ m_b₁ m_ag₁ b₁,
        uB_T ⟨P.rounds, by omega⟩ (((m, m_b), m_ag), b') (((m₁, m_b₁), m_ag₁), b₁) *
          (applyMat (liftA (embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none)))
            ψ_T_sub).ofLp ((a, (g, a_b)), (((m₁, m_b₁), m_ag₁), b₁)) * P.initM.ofLp m_fresh =
        uB_T ⟨P.rounds, by omega⟩ (((m, m_b), m_ag), b') (((m₁, m_b₁), m_ag₁), b₁) *
          (if a_b = false then
            ∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
              ψ_T_mid.ofLp (a', m₁, ((m_b₁, m_ag₁), (b₁, m_fresh)))
           else 0) := by
      intro m₁ m_b₁ m_ag₁ b₁; rw [mul_assoc, hA]
    dsimp only [ψ_T_sub, ψ_init] at hpush ⊢
    simp_rw [hpush]
    by_cases hab : a_b = false
    · simp only [hab, ↓reduceIte, hpre_eq, Finset.mul_sum]
      have hswap5 : ∀ {X : Type} [Fintype X] (F : P.M → Bool → X → B' → P.A → ℂ),
          (∑ m₁, ∑ mb, ∑ mag, ∑ b₁, ∑ a', F m₁ mb mag b₁ a') =
          ∑ a', ∑ m₁, ∑ mb, ∑ mag, ∑ b₁, F m₁ mb mag b₁ a' := by
        intro X _ F
        let e : (P.M × Bool × X × B' × P.A) ≃ (P.A × P.M × Bool × X × B') :=
          { toFun := fun ⟨m₁, mb, mag, b₁, a'⟩ => ⟨a', m₁, mb, mag, b₁⟩
            invFun := fun ⟨a', m₁, mb, mag, b₁⟩ => ⟨m₁, mb, mag, b₁, a'⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
          e.sum_comp (fun q => F q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 q.1)
      rw [hswap5 (X := Bool × Option Bool)]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m₁ _ =>
        Finset.sum_congr rfl fun mb _ => Finset.sum_congr rfl fun mag _ =>
          Finset.sum_congr rfl fun b₁ _ => by ring
    · simp [hab]
  have hT0_eq : (redRabinToCF P).bobCheatAliceMarg T (some false) = rotBobSuccessProb P T₀ := by
    have hnormM : ∑ m_fresh : P.M, ‖P.initM.ofLp m_fresh‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, P.initM_norm, one_pow]
    rw [hmarg]
    have hmul1 : (∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
          ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          if xor (assertBit g) (xor a_b m_b) = false then
            ‖ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b'))‖ ^ 2 else 0) =
        ∑ m_fresh : P.M, ∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
          ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          if xor (assertBit g) (xor a_b m_b) = false then
            ‖ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b')) * P.initM.ofLp m_fresh‖ ^ 2
          else 0 := by
      calc _ = (∑ m_fresh : P.M, ‖P.initM.ofLp m_fresh‖ ^ 2) *
              (∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
                ∑ m_ag : Bool × Option Bool, ∑ b' : B',
                if xor (assertBit g) (xor a_b m_b) = false then
                  ‖ψ_afterB.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), b'))‖ ^ 2 else 0) := by
            rw [hnormM, one_mul]
        _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m_fresh _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun g _ =>
              Finset.sum_congr rfl fun a_b _ => Finset.sum_congr rfl fun m _ =>
                Finset.sum_congr rfl fun m_b _ => Finset.sum_congr rfl fun m_ag _ =>
                  Finset.sum_congr rfl fun b' _ => ?_
            split_ifs
            · rw [norm_mul, mul_pow, mul_comm]
            · simp
    rw [hmul1]
    simp_rw [hψ_afterB_eq]
    have hcollapse_ab : ∀ m_fresh a g,
        (∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          if xor (assertBit g) (xor a_b m_b) = false then
            ‖if a_b = false then
              ∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
                ψ_pre.ofLp (a', m_fresh, ((m_b, m_ag), (b', m))) else 0‖ ^ 2 else 0) =
        ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          if m_b = assertBit g then
            ‖∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
              ψ_pre.ofLp (a', m_fresh, ((m_b, m_ag), (b', m)))‖ ^ 2 else 0 := by
      intro m_fresh a g
      rw [Finset.sum_eq_single false]
      · simp only [↓reduceIte, Bool.false_xor]
        have hxor : ∀ m_b : Bool, xor (assertBit g) m_b = false ↔ m_b = assertBit g := by
          intro m_b; cases assertBit g <;> cases m_b <;> decide
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m_b _ =>
          Finset.sum_congr rfl fun m_ag _ => Finset.sum_congr rfl fun b' _ => by
            simp [hxor m_b]
      · intro x _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcollapse_ab]
    have hswap_g :
        (∑ m_fresh : P.M, ∑ a : P.A, ∑ g : Option Bool, ∑ m : P.M, ∑ m_b : Bool,
          ∑ m_ag : Bool × Option Bool, ∑ b' : B',
          if m_b = assertBit g then
            ‖∑ a' : P.A, povmDilationUnitary P.measA none (a, g) (a', none) *
              ψ_pre.ofLp (a', m_fresh, ((m_b, m_ag), (b', m)))‖ ^ 2 else 0) =
        ∑ g : Option Bool, ∑ m_fresh : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool,
          ∑ b' : B', ∑ m : P.M,
          if m_b = assertBit g then
            (∑ a₁ : P.A, ∑ a₂ : P.A, P.measA.effect g a₂ a₁ *
              (ψ_pre.ofLp (a₁, m_fresh, ((m_b, m_ag), (b', m))) *
                star (ψ_pre.ofLp (a₂, m_fresh, ((m_b, m_ag), (b', m)))))).re
          else 0 := by
      have hre : ∀ {X : Type} [Fintype X]
          (F : P.M → P.A → Option Bool → P.M → Bool → X → B' → ℝ),
          (∑ mf, ∑ a, ∑ g, ∑ m, ∑ mb, ∑ mag, ∑ b', F mf a g m mb mag b') =
          ∑ g, ∑ mf, ∑ mb, ∑ mag, ∑ b', ∑ m, ∑ a, F mf a g m mb mag b' := by
        intro X _ F
        let e : (P.M × P.A × Option Bool × P.M × Bool × X × B') ≃
            (Option Bool × P.M × Bool × X × B' × P.M × P.A) :=
          { toFun := fun ⟨mf, a, g, m, mb, mag, b'⟩ => ⟨g, mf, mb, mag, b', m, a⟩
            invFun := fun ⟨g, mf, mb, mag, b', m, a⟩ => ⟨mf, a, g, m, mb, mag, b'⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
          e.sum_comp (fun q => F q.2.1 q.2.2.2.2.2.2 q.1 q.2.2.2.2.2.1 q.2.2.1 q.2.2.2.1
            q.2.2.2.2.1)
      rw [hre (X := Bool × Option Bool)]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun mf _ =>
        Finset.sum_congr rfl fun mb _ => Finset.sum_congr rfl fun mag _ =>
          Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun m _ => ?_
      by_cases hmb : mb = assertBit g
      · simp only [hmb, ↓reduceIte]
        exact sum_povmDilation_norm_sq P.measA none g _
      · simp [hmb]
    rw [hswap_g, rotBobSuccessProb_eq]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [show T₀ = CheatingBob.ofFintype P B'' initB₀ hinitB₀_norm uB₀ huB₀_mem measB₀ from rfl,
      P.bobCheatProb_ofFintype]
    change _ = jointProb (M := P.M) P.measA ((POVM.basis (ι := B'')).map (fun p : B'' => p.1.1))
      ψ_pre g (assertBit g)
    rw [jointProb_basis_right_map]
    have hexpR : ∀ (F : P.M → B'' → ℝ),
        (∑ mf : P.M, ∑ b₂ : B'', F mf b₂) =
        ∑ mf : P.M, ∑ mb : Bool, ∑ mag : Bool × Option Bool, ∑ b' : B', ∑ m : P.M,
          F mf ((mb, mag), (b', m)) := fun F => by
      refine Finset.sum_congr rfl fun mf _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun mb _ => Finset.sum_congr rfl fun mag _ => ?_
      rw [Fintype.sum_prod_type]
    exact (hexpR (fun mf b₂ =>
      if b₂.1.1 = assertBit g then
        (∑ a₁ : P.A, ∑ a₂ : P.A, P.measA.effect g a₂ a₁ *
          (ψ_pre.ofLp (a₁, mf, b₂) * star (ψ_pre.ofLp (a₂, mf, b₂)))).re
      else 0)).symm
  exact hT0_eq ▸ rotBobSuccessProb_le_cheatingProb P T₀

private theorem redRabinToCF_bobCheatingProb_le (P : ROTProtocol) :
    cfBobCheatingProb (redRabinToCF P) false ≤ rotBobCheatingProb P := by
  refine cfBobCheatingProb_le fun T => ?_
  by_cases hR0 : P.rounds = 0
  · exact redRabinToCF_bobCheatingProb_le_zero P hR0 T
  · exact redRabinToCF_bobCheatingProb_le_pos P (Nat.pos_of_ne_zero hR0) T

private theorem redRabinToCF_bobCheatingProb_ge (P : ROTProtocol) :
    rotBobCheatingProb P ≤ cfBobCheatingProb (redRabinToCF P) false := by
  refine rotBobCheatingProb_le fun T₀ => ?_
  let B₀ := Fin (T₀.ancDim + 1)
  let B' := B₀ × Bool
  let initB' : EuclideanSpace ℂ B' := prodState T₀.initB (basisKet false)
  have hinitB'_norm : ‖initB'‖ = 1 := by
    rw [norm_prodState, T₀.initB_norm, norm_basisKet, mul_one]
  let eMB : (RedCFM P × B') ≃ (P.M × B₀) × ((Bool × (Bool × Option Bool)) × Bool) :=
    { toFun := fun ⟨⟨⟨m, m_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩ => ⟨⟨m, b₀⟩, ⟨⟨m_b, m_ag⟩, g_b⟩⟩
      invFun := fun ⟨⟨m, b₀⟩, ⟨⟨m_b, m_ag⟩, g_b⟩⟩ => ⟨⟨⟨m, m_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eBDil : (RedCFM P × B') ≃ (B₀ × Bool) × RedCFM P :=
    { toFun := fun ⟨m_all, b'⟩ => ⟨b', m_all⟩
      invFun := fun ⟨b', m_all⟩ => ⟨m_all, b'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let permSendB : Equiv.Perm (RedCFM P × B') :=
    { toFun := fun ⟨⟨⟨m, m_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩ => ⟨⟨⟨m, xor m_b g_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩
      invFun := fun ⟨⟨⟨m, m_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩ => ⟨⟨⟨m, xor m_b g_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩
      left_inv := fun ⟨⟨⟨m, m_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩ => by
        dsimp only
        refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
        cases m_b <;> cases g_b <;> rfl
      right_inv := fun ⟨⟨⟨m, m_b⟩, m_ag⟩, ⟨b₀, g_b⟩⟩ => by
        dsimp only
        refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
        cases m_b <;> cases g_b <;> rfl }
  let uB' : Fin (P.rounds + 2) → Matrix (RedCFM P × B') (RedCFM P × B') ℂ := fun k =>
    if hk : k.1 < P.rounds then
      embedUnitary eMB (T₀.unitaryB ⟨k.1, hk⟩)
    else if k.1 = P.rounds then
      permUnitary permSendB * embedUnitary eBDil (povmDilationUnitary T₀.measB false)
    else
      1
  have huB'_mem : ∀ k, uB' k ∈ unitaryGroup (RedCFM P × B') ℂ := fun k => by
    dsimp only [uB']; split_ifs with hk hkr
    · exact embedUnitary_mem_unitaryGroup _ (T₀.unitaryB_mem ⟨k.1, hk⟩)
    · exact mul_mem (permUnitary_mem_unitaryGroup _)
        (embedUnitary_mem_unitaryGroup _ (povmDilationUnitary_mem_unitaryGroup T₀.measB false))
    · exact one_mem _
  let T := CheatingBob.ofFintype (redRabinToCF P) B' initB' hinitB'_norm uB' huB'_mem
    (POVM.const ())
  have hT_eq : (redRabinToCF P).bobCheatAliceMarg T (some false) = rotBobSuccessProb P T₀ := by
    let ψ_T0 := P.bobCheatState T₀
    let ψ_init' : EuclideanSpace ℂ (RedCFA P × (RedCFM P × B')) :=
      prodState (redInitA P) (prodState (redInitM P) initB')
    have hrunP : ∀ (k : ℕ) (hk : k ≤ P.rounds),
        ∀ (a : P.A) (g : Option Bool) (a_b : Bool) (m : P.M) (m_b : Bool)
          (m_ag : Bool × Option Bool) (b₀ : B₀) (g_b : Bool),
          (runRounds k (fun i => redUnitaryA P ⟨i.1, by omega⟩) (fun i => uB' ⟨i.1, by omega⟩)
            ψ_init').ofLp ((a, (g, a_b)), (((m, m_b), m_ag), (b₀, g_b))) =
          (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩)
            (fun i => T₀.unitaryB ⟨i.1, by omega⟩)
            (prodState P.initA (prodState P.initM T₀.initB))).ofLp (a, m, b₀) *
            (if g = none ∧ a_b = false ∧ m_b = false ∧ m_ag = (false, none) ∧ g_b = false
             then 1 else 0) := by
      intro k
      induction k with
      | zero =>
        intro _ a g a_b m m_b m_ag b₀ g_b
        rw [runRounds_zero, runRounds_zero]
        simp only [ψ_init', redInitA, redInitM, initB', prodState_apply, basisKet_apply]
        by_cases hg : g = none <;> cases a_b <;> cases m_b <;> cases g_b <;>
          by_cases hmag : m_ag = (false, none) <;> simp [hg, hmag]
      | succ k ih =>
        intro hk a g a_b m m_b m_ag b₀ g_b
        have hklt : k < P.rounds := hk
        have hprev := ih (Nat.le_of_succ_le hk)
        rw [runRounds_succ, runRounds_succ]
        simp only [Fin.val_last, Fin.val_castSucc]
        have hUA : redUnitaryA P ⟨k, by omega⟩ =
            embedUnitary (redEquivAM P) (P.unitaryA ⟨k, hklt⟩) := by
          simp only [redUnitaryA_eq, hklt, ↓reduceDIte]
        have hUB : uB' ⟨k, by omega⟩ = embedUnitary eMB (T₀.unitaryB ⟨k, hklt⟩) := by
          simp only [uB', hklt, ↓reduceDIte]
        have hstepA : ∀ a₁ m₁ b₁,
            (applyMat (liftA (redUnitaryA P ⟨k, by omega⟩))
              (runRounds k (fun i => redUnitaryA P ⟨i.1, by omega⟩)
                (fun i => uB' ⟨i.1, by omega⟩) ψ_init')).ofLp
                ((a₁, (g, a_b)), (((m₁, m_b), m_ag), (b₁, g_b))) =
            (applyMat (liftA (P.unitaryA ⟨k, hklt⟩))
              (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩)
                (fun i => T₀.unitaryB ⟨i.1, by omega⟩)
                (prodState P.initA (prodState P.initM T₀.initB)))).ofLp (a₁, m₁, b₁) *
              (if g = none ∧ a_b = false ∧ m_b = false ∧ m_ag = (false, none) ∧ g_b = false
               then 1 else 0) := by
          intro a₁ m₁ b₁
          rw [hUA, applyMat_liftA_embedUnitary, applyMat_liftA_apply]
          simp only [redEquivAM_apply, redEquivAM_symm_apply,
            Fintype.sum_prod_type]
          simp_rw [hprev]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m' _ => by ring
        rw [hUB, applyMat_liftB_embedUnitary, applyMat_liftB_apply]
        simp only [eMB, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        simp_rw [hstepA]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => by ring
    let ψ_fin := runRounds (P.rounds + 2) (redUnitaryA P) uB' ψ_init'
    have hfin_apply : ∀ a g a_b m m_b m_ag b₀ g_b,
        ψ_fin.ofLp ((a, (g, a_b)), (((m, m_b), m_ag), (b₀, g_b))) =
        if a_b = g_b ∧ m_b = g_b ∧ m_ag = (assertBit g, g) then
          ∑ a' : P.A, ∑ b' : B₀,
            povmDilationUnitary P.measA none (a, g) (a', none) *
            povmDilationUnitary T₀.measB false (b₀, g_b) (b', false) *
            ψ_T0.ofLp (a', m, b')
        else 0 := by
      intro a g a_b m m_b m_ag b₀ g_b
      let ψ_P := runRounds P.rounds (fun i => redUnitaryA P ⟨i.1, by omega⟩)
        (fun i => uB' ⟨i.1, by omega⟩) ψ_init'
      have hψP : ∀ a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁,
          ψ_P.ofLp ((a₁, (g₁, a_b₁)), (((m₁, m_b₁), m_ag₁), (b₁, g_b₁))) =
          ψ_T0.ofLp (a₁, m₁, b₁) *
            (if g₁ = none ∧ a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧ g_b₁ = false
             then 1 else 0) := by
        intro a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁
        have h0 := hrunP P.rounds le_rfl a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁
        have hT0eq : runRounds P.rounds (fun i => P.unitaryA ⟨i.1, i.2⟩)
            (fun i => T₀.unitaryB ⟨i.1, i.2⟩)
            (prodState P.initA (prodState P.initM T₀.initB)) = ψ_T0 := by
          dsimp only [ψ_T0]; rw [P.bobCheatState_eq]
        rw [hT0eq] at h0
        exact h0
      have hstep1A : ∀ a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁,
          (applyMat (liftA (redUnitaryA P ⟨P.rounds, by omega⟩)) ψ_P).ofLp
            ((a₁, (g₁, a_b₁)), (((m₁, m_b₁), m_ag₁), (b₁, g_b₁))) =
          if a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧ g_b₁ = false then
            ∑ a' : P.A, povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
              ψ_T0.ofLp (a', m₁, b₁)
          else 0 := by
        intro a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁
        have hUA : redUnitaryA P ⟨P.rounds, by omega⟩ =
            embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none) := by
          simp [redUnitaryA_eq]
        rw [hUA, applyMat_liftA_embedUnitary]
        simp only [redEquivADil_apply, redEquivADil_symm_apply,
          Fintype.sum_prod_type]
        simp_rw [hψP]
        by_cases hcond : a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧ g_b₁ = false
        · conv_rhs => simp only [hcond, and_self, ↓reduceIte]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_eq_single none]
          · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, ↓reduceIte, mul_one]
          · intro x _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · conv_rhs => simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun g' _ => ?_
          have hfalse : ¬ (g' = none ∧ a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
              g_b₁ = false) := fun h => hcond h.2
          simp only [hfalse, ↓reduceIte, mul_zero]
      have hstep1 : ∀ a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁,
          (applyMat (liftB (uB' ⟨P.rounds, by omega⟩))
            (applyMat (liftA (redUnitaryA P ⟨P.rounds, by omega⟩)) ψ_P)).ofLp
            ((a₁, (g₁, a_b₁)), (((m₁, m_b₁), m_ag₁), (b₁, g_b₁))) =
          if a_b₁ = false ∧ m_b₁ = g_b₁ ∧ m_ag₁ = (false, none) then
            ∑ a' : P.A, ∑ b' : B₀,
              povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
              povmDilationUnitary T₀.measB false (b₁, g_b₁) (b', false) *
              ψ_T0.ofLp (a', m₁, b')
          else 0 := by
        intro a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ g_b₁
        have hUB : uB' ⟨P.rounds, by omega⟩ =
            permUnitary permSendB * embedUnitary eBDil (povmDilationUnitary T₀.measB false) := by
          simp [uB']
        rw [hUB, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
        have hs1 : permSendB.symm (((m₁, m_b₁), m_ag₁), (b₁, g_b₁)) =
            (((m₁, xor m_b₁ g_b₁), m_ag₁), (b₁, g_b₁)) := rfl
        rw [hs1, applyMat_liftB_embedUnitary]
        simp only [eBDil, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        simp_rw [hstep1A]
        have hxor : xor m_b₁ g_b₁ = false ↔ m_b₁ = g_b₁ := by
          cases m_b₁ <;> cases g_b₁ <;> decide
        by_cases hcond : a_b₁ = false ∧ m_b₁ = g_b₁ ∧ m_ag₁ = (false, none)
        · conv_rhs => simp only [hcond, and_self, ↓reduceIte]
          have hcond' : a_b₁ = false ∧ xor m_b₁ g_b₁ = false ∧
              m_ag₁ = (false, none) := ⟨hcond.1, hxor.mpr hcond.2.1, hcond.2.2⟩
          have hg : ∀ b' : B₀,
              (∑ g_b' : Bool,
                povmDilationUnitary T₀.measB false (b₁, g_b₁) (b', g_b') *
                  if a_b₁ = false ∧ xor m_b₁ g_b₁ = false ∧ m_ag₁ = (false, none) ∧
                     g_b' = false then
                    ∑ a' : P.A, povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
                      ψ_T0.ofLp (a', m₁, b')
                  else 0) =
              ∑ a' : P.A,
                povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
                povmDilationUnitary T₀.measB false (b₁, g_b₁) (b', false) *
                ψ_T0.ofLp (a', m₁, b') := by
            intro b'
            rw [Finset.sum_eq_single false]
            · simp only [hcond'.1, hcond'.2.1, hcond'.2.2, and_self, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => by ring
            · intro x _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hg]
          rw [Finset.sum_comm]
        · conv_rhs => simp only [hcond, ↓reduceIte]
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun g_b' _ => ?_
          have hfalse : ¬ (a_b₁ = false ∧ xor m_b₁ g_b₁ = false ∧
              m_ag₁ = (false, none) ∧ g_b' = false) := by
            rintro ⟨h1, h2, h3, _⟩; exact hcond ⟨h1, hxor.mp h2, h3⟩
          simp only [hfalse, ↓reduceIte, mul_zero]
      dsimp only [ψ_fin]
      rw [runRounds_succ, runRounds_succ]
      have hUA2 : redUnitaryA P (Fin.last (P.rounds + 1)) = permUnitary (redPermA2 P) := by
        simp [redUnitaryA_eq, Fin.last]
      have hUB2 : uB' (Fin.last (P.rounds + 1)) = 1 := by simp [uB', Fin.last]
      rw [hUA2, hUB2, applyMat_liftB_one_apply, applyMat_liftA_permUnitary_apply]
      have hsA : (redPermA2 P).symm ((a, (g, a_b)), ((m, m_b), m_ag)) =
          ((a, (g, xor a_b m_b)), ((m, m_b), pairPerm (assertBit g, g) m_ag)) := rfl
      rw [hsA]
      change (applyMat (liftB (uB' ⟨P.rounds, by omega⟩))
        (applyMat (liftA (redUnitaryA P ⟨P.rounds, by omega⟩)) ψ_P)).ofLp _ = _
      rw [hstep1]
      have hiff : (xor a_b m_b = false ∧ m_b = g_b ∧
          pairPerm (assertBit g, g) m_ag = (false, none)) ↔
          (a_b = g_b ∧ m_b = g_b ∧ m_ag = (assertBit g, g)) := by
        constructor
        · rintro ⟨h1, rfl, h3⟩
          have ha : a_b = m_b := by
            cases a_b <;> cases m_b <;> first | rfl | exact absurd h1 (by decide)
          exact ⟨ha, rfl, (pairPerm_eq_default_iff _ _).mp h3⟩
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨Bool.xor_self _, rfl, (pairPerm_eq_default_iff _ _).mpr rfl⟩
      exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
    rw [(redRabinToCF P).bobCheatAliceMarg_eq, Fintype.sum_unique]
    have hmarg_eq : (redRabinToCF P).bobCheatProb T (some false) () =
        jointProb (M := RedCFM P) ((POVM.basis (ι := RedCFA P)).map redCFAliceOut)
          ((POVM.basis (ι := B')).map fun _ => ()) ψ_fin (some false) () := by
      have h1 := (redRabinToCF P).bobCheatProb_ofFintype B' initB' hinitB'_norm uB' huB'_mem
        (POVM.const ()) (some false) ()
      exact h1.trans (by rw [povm_const_eq_basis_map B']; rfl)
    rw [hmarg_eq, jointProb_basis_map, expand_redCFB_sum]
    simp only [and_true]
    have hexp_b : ∀ F : B' → ℝ, (∑ b' : B', F b') = ∑ b₀ : B₀, ∑ g_b : Bool, F (b₀, g_b) :=
      fun F => Fintype.sum_prod_type F
    simp_rw [hexp_b, hfin_apply]
    have hswap8 : ∀ {X : Type} [Fintype X]
        (F : P.A → Option Bool → Bool → P.M → Bool → X → B₀ → Bool → ℝ),
        (∑ a, ∑ g, ∑ a_b, ∑ m, ∑ m_b, ∑ m_ag, ∑ b₀, ∑ g_b, F a g a_b m m_b m_ag b₀ g_b) =
        ∑ g, ∑ a, ∑ m, ∑ b₀, ∑ g_b, ∑ a_b, ∑ m_b, ∑ m_ag, F a g a_b m m_b m_ag b₀ g_b := by
      intro X _ F
      let eC : (P.A × Option Bool × Bool × P.M × Bool × X × B₀ × Bool) ≃
          (Option Bool × P.A × P.M × B₀ × Bool × Bool × Bool × X) :=
        { toFun := fun ⟨a, g, a_b, m, m_b, m_ag, b₀, g_b⟩ => ⟨g, a, m, b₀, g_b, a_b, m_b, m_ag⟩
          invFun := fun ⟨g, a, m, b₀, g_b, a_b, m_b, m_ag⟩ => ⟨a, g, a_b, m, m_b, m_ag, b₀, g_b⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simpa only [Fintype.sum_prod_type, eC, Equiv.coe_fn_mk] using
        eC.sum_comp (fun q => F q.2.1 q.1 q.2.2.2.2.2.1 q.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2
          q.2.2.2.1 q.2.2.2.2.1)
    rw [hswap8 (X := Bool × Option Bool), rotBobSuccessProb_eq]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [P.bobCheatProb_eq,
      ← povmDilation_joint_sum P.measA none g T₀.measB false (assertBit g) ψ_T0]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun b₀ _ => ?_
    rw [Finset.sum_eq_single (assertBit g)]
    · rw [Finset.sum_eq_single (assertBit g)]
      · rw [Finset.sum_eq_single (assertBit g)]
        · rw [Finset.sum_eq_single (assertBit g, g)]
          · simp only [redCFAliceOut_apply, Bool.xor_self, and_self, ↓reduceIte]; rfl
          · intro x _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro g_b _ hne
      rw [Finset.sum_eq_single g_b]
      · rw [Finset.sum_eq_single g_b]
        · rw [Finset.sum_eq_single (assertBit g, g)]
          · have hx : xor (assertBit g) g_b ≠ false := by
              intro hc
              generalize hb : assertBit g = b at hc hne
              cases b <;> cases g_b <;> first | exact hne rfl | exact absurd hc (by decide)
            simp only [redCFAliceOut_apply, Option.some.injEq, hx, Bool.true_eq_false, ↓reduceIte]
          · intro x _ hne'; simp [hne']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hne'; simp [hne']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro x _ hne'; simp [hne']
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact hT_eq ▸ bobCheatAliceMarg_le_cfBobCheatingProb (redRabinToCF P) T false

/-- Lemma 1.8 Part 2 (`lemma:LB`, `main.tex:575-583, 859-864`): dishonest Bob's cheating
probability for `HEADS` (`0`) in Protocol 5 is `P_{B,0} = P_B^*`. -/
theorem redRabinToCF_bobCheatingProb (P : ROTProtocol) :
    cfBobCheatingProb (redRabinToCF P) false = rotBobCheatingProb P :=
  le_antisymm (redRabinToCF_bobCheatingProb_le P) (redRabinToCF_bobCheatingProb_ge P)

/-- Lemma 1.8 (`lemma:LB`, `main.tex:575-583`): exact cheating probabilities for Protocol 5. -/
theorem redRabinToCF_security (P : ROTProtocol) :
    cfAliceCheatingProb (redRabinToCF P) false = 1 / 2 + (1 / 2) * rotAliceCheatingProb P ∧
    cfBobCheatingProb (redRabinToCF P) false = rotBobCheatingProb P :=
  ⟨redRabinToCF_aliceCheatingProb P, redRabinToCF_bobCheatingProb P⟩

/-! ### Theorem 1.9: Unconditional Lower Bound on Quantum ROT (`main.tex:587-601`) -/

/-- Theorem 1.9 (`thm:LB`, `main.tex:599-601`): every complete quantum protocol for Rabin
oblivious transfer has cheating advantage `γ ≥ (2/3)(√7 - 1)`. -/
theorem rotGamma_ge_lower_bound (P : ROTProtocol) (hP : IsROTComplete P) :
    (2 / 3 : ℝ) * (Real.sqrt 7 - 1) ≤ rotGamma P := by
  have hcf := redRabinToCF_complete P hP
  have hkit := kitaev_lower_bound (redRabinToCF P) hcf false
  rw [redRabinToCF_aliceCheatingProb P, redRabinToCF_bobCheatingProb P] at hkit
  have hPA : rotAliceCheatingProb P ≤ (3 / 4 : ℝ) * rotGamma P := by
    have h1 : rotGammaA P ≤ rotGamma P := by rw [rotGamma_eq]; exact le_max_left _ _
    rw [rotGammaA_eq] at h1
    linarith
  have hPB : rotBobCheatingProb P ≤ (1 / 2 : ℝ) * rotGamma P := by
    have h1 : rotGammaB P ≤ rotGamma P := by rw [rotGamma_eq]; exact le_max_right _ _
    rw [rotGammaB_eq] at h1
    linarith
  have hPB_nn : 0 ≤ rotBobCheatingProb P :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (rotBobCheatingProb_ge_half P)
  have hγ_nn : 0 ≤ rotGamma P := by linarith
  have hquad : 1 / 2 ≤ (1 / 2 + (1 / 2) * ((3 / 4 : ℝ) * rotGamma P)) * ((1 / 2) * rotGamma P) :=
    hkit.trans (mul_le_mul (by linarith) hPB hPB_nn (by linarith))
  have hpoly : 8 ≤ 3 * (rotGamma P) ^ 2 + 4 * rotGamma P := by linarith
  have hsq : (2 * Real.sqrt 7) ^ 2 ≤ (3 * rotGamma P + 2) ^ 2 := by
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos : 0 ≤ 3 * rotGamma P + 2 := by linarith
  have hsqrt_le : 2 * Real.sqrt 7 ≤ 3 * rotGamma P + 2 := by
    nlinarith [Real.sqrt_nonneg 7]
  linarith

/-- Numerical lower bound `(2/3)(√7 - 1) > 1.097` (`main.tex:600, 606`). -/
theorem lower_bound_gt_1097 : (1.097 : ℝ) < (2 / 3 : ℝ) * (Real.sqrt 7 - 1) := by
  have hsqrt : (2.6455 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- Strict impossibility of ideal quantum ROT: `(2/3)(√7 - 1) > 1` (`main.tex:595, 600`). -/
theorem lower_bound_gt_one : (1 : ℝ) < (2 / 3 : ℝ) * (Real.sqrt 7 - 1) :=
  lt_trans (by norm_num) lower_bound_gt_1097

end Papers.arxiv_2507_04015
