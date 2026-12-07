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

public import Papers.arxiv_2507_04015.ProtocolASRParallelComplete
public import Papers.arxiv_2507_04015.ProtocolASRParallelAlice
public import Papers.arxiv_2507_04015.ProtocolASRParallelBobUpper
import Papers.arxiv_2507_04015.ProtocolASRBobDuals

/-!
# Cheating Bob Lower Bound and Security Summary for Parallel Protocol 4

Completes the full security analysis (Theorem C.1, Lemma C.2, and Lemma 1.7 `lemma:ROTFrom12ASR`,
`main.tex:458-504, 795-829`) for the literal `N - ⌊√N⌋`-instance parallel formulation
`protocolASRParallel N` of Protocol 4:

* `protocolASRParallel_bobCheatingProb_ge`: for every `N ≥ 2`, cheating Bob can simultaneously
  achieve success probability `3/4` on every untested instance `r : UntestedIdx N`, hence
  `3/4 ≤ asrParallelBobCheatingProb N hN`.
* `protocolASRParallel_bobCheatingProb_tendsto`: Lemma C.2 (`P_B^*(N) → 3/4` as `N → ∞`).
* `protocolASRParallel_security`: Lemma 1.7 (`lemma:ROTFrom12ASR`, `main.tex:502-504`) for
  `protocolASRParallel`: completeness for all `N : ℕ`, exact Alice cheating probability
  `P_A^* = cos²(π/8) = (2 + √2)/4` and `γ_A = (2 + √2)/3 ∈ (1.138, 1.139)` for all `N : ℕ` and
  all `r : UntestedIdx N`, `3/4 ≤ P_B^*(N)` for all `N ≥ 2`, and `P_B^*(N) → 3/4`,
  `γ_B(N) → 3/2`, `γ(N) → 3/2` as `N → ∞`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Lower bound `3 / 4 ≤ P_B^*(N)` for all `N ≥ 2` -/

private lemma sum_kronecker_left {α β γ : Type*}
    (F : γ → Matrix α α ℂ) (K : Matrix β β ℂ) (s : Finset γ) :
    (∑ x ∈ s, F x ⊗ₖ K) = (∑ x ∈ s, F x) ⊗ₖ K := by
  ext a b
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

private lemma sum_kronecker_right {α β γ δ : Type*}
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) (M : δ → Matrix γ γ ℂ) (s : Finset δ) :
    (∑ x ∈ s, A ⊗ₖ (B ⊗ₖ M x)) = A ⊗ₖ (B ⊗ₖ ∑ x ∈ s, M x) := by
  ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

private lemma pm_pureState_sum : pureState (pmKet false) + pureState (pmKet true) = 1 := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  ext b₁ b₂
  simp only [Matrix.add_apply, pureState_apply, pmKet_apply, Matrix.one_apply]
  cases b₁ <;> cases b₂ <;> simp [hst, hmul, hhalf]

private noncomputable def parBobInit (N : ℕ) :
    EuclideanSpace ℂ (QReg N × (Fin N → Bool) × TestSubset N) :=
  WithLp.toLp 2 fun b =>
    if b.2.2 = defaultTestSubset N then
      ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
        ∏ i : Fin N, (asrPsi (false, b.2.1 i)).ofLp (b.1 i)
    else 0

private lemma norm_parBobInit (N : ℕ) : ‖parBobInit N‖ = 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hinv : ‖((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹‖ ^ 2 = ((2 : ℝ) ^ N)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (le_of_lt h2pos)]
  have hsq : ‖parBobInit N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin N → Bool)]
    have hS : ∀ (q : QReg N) (y : Fin N → Bool),
        (∑ S : TestSubset N, ‖(parBobInit N).ofLp (q, y, S)‖ ^ 2) =
        ((2 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (false, y i))).ofLp q‖ ^ 2 := by
      intro q y
      rw [Finset.sum_eq_single (defaultTestSubset N)]
      · simp only [parBobInit, ite_true, norm_mul, mul_pow, hinv, prodKet_apply]
      · intro S _ hne; simp [parBobInit, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hS]
    rw [Finset.sum_comm]
    have hq : ∀ y : Fin N → Bool,
        (∑ q : QReg N, ((2 : ℝ) ^ N)⁻¹ *
          ‖(prodKet (fun i => asrPsi (false, y i))).ofLp q‖ ^ 2) = ((2 : ℝ) ^ N)⁻¹ := by
      intro y; rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_prodKet_sq]
      simp [norm_asrPsi]
    simp_rw [hq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (parBobInit N)]

private def parBobEq0 (N : ℕ) :
    (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) ≃
      (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) where
  toFun := fun ⟨m, b⟩ => ((b.1, m.2), (m.1, b.2))
  invFun := fun ⟨m, b⟩ => ((b.1, m.2), (m.1, b.2))
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private noncomputable def parBobEq1 (N : ℕ) :
    (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) ≃
      (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) where
  toFun := fun mb =>
    let S := mb.1.2.1
    let xS : TestAnn N := fun k => (false, mb.2.2.1 (testedIndex S k))
    ((mb.1.1, S, (xorTestAnn mb.1.2.2.1 xS, mb.1.2.2.2)),
      (mb.2.1, mb.2.2.1, Equiv.swap (defaultTestSubset N) S mb.2.2.2))
  invFun := fun mb =>
    let S := mb.1.2.1
    let xS : TestAnn N := fun k => (false, mb.2.2.1 (testedIndex S k))
    ((mb.1.1, S, (xorTestAnn mb.1.2.2.1 xS, mb.1.2.2.2)),
      (mb.2.1, mb.2.2.1, Equiv.swap (defaultTestSubset N) S mb.2.2.2))
  left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => by simp [xorTestAnn_self_cancel]
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => by simp [xorTestAnn_self_cancel]

private noncomputable def parBobU (N : ℕ) :
    Fin 3 →
      Matrix (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N)
        (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) ℂ :=
  let _ : DecidableEq (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) :=
    @instDecidableEqProd _ _ (Classical.decEq (ASRMsgParallel N)) inferInstance
  fun r =>
    if r = 0 then permUnitary (parBobEq0 N) else if r = 1 then permUnitary (parBobEq1 N) else 1

private lemma parBobU_mem (N : ℕ) (r : Fin 3) :
    let _ : DecidableEq (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) :=
      @instDecidableEqProd _ _ (Classical.decEq (ASRMsgParallel N)) inferInstance
    parBobU N r ∈
      unitaryGroup (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) ℂ := by
  let _ : DecidableEq (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) :=
    @instDecidableEqProd _ _ (Classical.decEq (ASRMsgParallel N)) inferInstance
  by_cases h0 : r = 0
  · simp only [parBobU, h0, ite_true]; exact permUnitary_mem_unitaryGroup (parBobEq0 N)
  · by_cases h1 : r = 1
    · subst h1; simp only [parBobU, show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
      exact permUnitary_mem_unitaryGroup (parBobEq1 N)
    · simp only [parBobU, h0, h1, ite_false]; exact one_mem _

private noncomputable def parYProdEff (N : ℕ) (S : TestSubset N) (b : UntestedIdx N → Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y₁ y₂ =>
    (∏ k : Fin (Nat.sqrt N),
        if y₁ (testedIndex S k) = y₂ (testedIndex S k) then (1 : ℂ) else 0) *
      (∏ r : UntestedIdx N,
        pureState (pmKet (b r)) (y₁ (untestedIndex S r)) (y₂ (untestedIndex S r)))

private lemma parYProdEff_posSemidef (N : ℕ) (S : TestSubset N) (b : UntestedIdx N → Bool) :
    (parYProdEff N S b).PosSemidef := by
  let pmProdKet : EuclideanSpace ℂ (UntestedIdx N → Bool) :=
    WithLp.toLp 2 fun u => ∏ r : UntestedIdx N, (pmKet (b r)).ofLp (u r)
  have hpure_pmProd : ∀ u₁ u₂ : UntestedIdx N → Bool,
      pureState pmProdKet u₁ u₂ =
        ∏ r : UntestedIdx N, pureState (pmKet (b r)) (u₁ r) (u₂ r) := by
    intro u₁ u₂
    simp only [pureState_apply, pmProdKet, star_prod, Finset.prod_mul_distrib]
  let eS : (Fin N → Bool) ≃ ((Fin (Nat.sqrt N) → Bool) × (UntestedIdx N → Bool)) :=
    { toFun := fun y => (fun k => y (testedIndex S k), fun r => y (untestedIndex S r))
      invFun := fun p i => match (splitTestEquiv S).symm i with
        | Sum.inl k => p.1 k
        | Sum.inr r => p.2 r
      left_inv := fun y => by
        funext i
        cases h : (splitTestEquiv S).symm i with
        | inl k =>
          have hk : testedIndex S k = i := by
            have := congrArg (splitTestEquiv S) h; simpa using this.symm
          dsimp only; rw [h]; exact congrArg y hk
        | inr r =>
          have hr : untestedIndex S r = i := by
            have := congrArg (splitTestEquiv S) h; simpa using this.symm
          dsimp only; rw [h]; exact congrArg y hr
      right_inv := fun ⟨p1, p2⟩ => Prod.ext
        (funext fun k => by simp [splitTestEquiv_symm_tested])
        (funext fun r => by simp [splitTestEquiv_symm_untested]) }
  have hsub : parYProdEff N S b =
      ((1 : Matrix (Fin (Nat.sqrt N) → Bool) (Fin (Nat.sqrt N) → Bool) ℂ) ⊗ₖ
        pureState pmProdKet).submatrix eS eS := by
    ext y₁ y₂
    simp only [parYProdEff, Matrix.of_apply, submatrix_apply, kroneckerMap_apply,
      Matrix.one_apply, hpure_pmProd, eS, Equiv.coe_fn_mk]
    congr 1
    by_cases h : (fun k => y₁ (testedIndex S k)) = fun k => y₂ (testedIndex S k)
    · have hprod : (∏ k : Fin (Nat.sqrt N),
          if y₁ (testedIndex S k) = y₂ (testedIndex S k) then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun k _ => by rw [congrFun h k]; simp
      rw [h, hprod]; simp
    · have hex : ∃ k : Fin (Nat.sqrt N), y₁ (testedIndex S k) ≠ y₂ (testedIndex S k) := by
        by_contra hall; push Not at hall; exact h (funext hall)
      rcases hex with ⟨k₀, hk₀⟩
      have hprod : (∏ k : Fin (Nat.sqrt N),
          if y₁ (testedIndex S k) = y₂ (testedIndex S k) then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
      rw [hprod]; simp [h]
  rw [hsub]
  exact (PosSemidef.one.kronecker (posSemidef_pureState pmProdKet)).submatrix eS

private lemma parYProdEff_sum (N : ℕ) (S : TestSubset N) :
    ∑ b : UntestedIdx N → Bool, parYProdEff N S b = 1 := by
  ext y₁ y₂
  simp only [Matrix.sum_apply, parYProdEff, Matrix.of_apply, Matrix.one_apply, ← Finset.mul_sum]
  have hprod_b :
      (∑ b : UntestedIdx N → Bool, ∏ r : UntestedIdx N,
        pureState (pmKet (b r)) (y₁ (untestedIndex S r)) (y₂ (untestedIndex S r))) =
      ∏ r : UntestedIdx N,
        if y₁ (untestedIndex S r) = y₂ (untestedIndex S r) then (1 : ℂ) else 0 := by
    rw [← Fintype.prod_sum (fun r (u : Bool) =>
      pureState (pmKet u) (y₁ (untestedIndex S r)) (y₂ (untestedIndex S r)))]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fintype.sum_bool]
    have h1 := congrFun (congrFun pm_pureState_sum
      (y₁ (untestedIndex S r))) (y₂ (untestedIndex S r))
    rw [add_comm] at h1
    simpa [Matrix.add_apply, Matrix.one_apply] using h1
  rw [hprod_b]
  rw [← prod_fin_splitTest S (fun i => if y₁ i = y₂ i then (1 : ℂ) else 0)]
  by_cases hy : y₁ = y₂
  · subst hy; simp
  · have hex : ∃ i : Fin N, y₁ i ≠ y₂ i := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    have hprod0 : (∏ i : Fin N, if y₁ i = y₂ i then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0]; simp [hy]

private noncomputable def parBobMeas (N : ℕ) :
    POVM (UntestedIdx N → Bool) (QReg N × (Fin N → Bool) × TestSubset N) where
  effect := fun b => Matrix.of fun b₁ b₂ =>
    if b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 then parYProdEff N b₁.2.2 b b₁.2.1 b₂.2.1 else 0
  posSemidef := fun b => by
    let eB : (QReg N × (Fin N → Bool) × TestSubset N) ≃
        ((QReg N × TestSubset N) × (Fin N → Bool)) :=
      { toFun := fun ⟨q, y, S⟩ => ((q, S), y)
        invFun := fun ⟨⟨q, S⟩, y⟩ => (q, y, S)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hblk : (Matrix.of fun b₁ b₂ : QReg N × (Fin N → Bool) × TestSubset N =>
          if b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 then
            parYProdEff N b₁.2.2 b b₁.2.1 b₂.2.1 else 0) =
        (∑ c : QReg N × TestSubset N,
          pureState (basisKet c) ⊗ₖ parYProdEff N c.2 b).submatrix eB eB := by
      ext ⟨q₁, y₁, S₁⟩ ⟨q₂, y₂, S₂⟩
      simp only [Matrix.of_apply, submatrix_apply, Matrix.sum_apply, kroneckerMap_apply,
        pureState_apply, basisKet_apply, eB]
      by_cases h : q₁ = q₂ ∧ S₁ = S₂
      · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]
        symm; rw [Finset.sum_eq_single (q₁, S₁)]
        · simp
        · intro c _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ite_false]; symm
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : (q₁, S₁) = c
        · subst h1
          have hne : (q₂, S₂) ≠ (q₁, S₁) := fun heq =>
            h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
          simp [hne]
        · simp [h1]
    rw [hblk]
    exact (Matrix.posSemidef_sum Finset.univ fun c _ =>
      (posSemidef_pureState _).kronecker (parYProdEff_posSemidef N c.2 b)).submatrix eB
  sum_effect := by
    ext ⟨q₁, y₁, S₁⟩ ⟨q₂, y₂, S₂⟩
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : q₁ = q₂ ∧ S₁ = S₂
    · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]
      have h1 := congrFun (congrFun (parYProdEff_sum N S₁) y₁) y₂
      simp only [Matrix.sum_apply, Matrix.one_apply] at h1
      rw [h1]
      by_cases hy : y₁ = y₂
      · subst hy; simp
      · have hne : (q₁, y₁, S₁) ≠ (q₁, y₂, S₁) := fun heq =>
          hy (Prod.mk.inj (Prod.mk.inj heq).2).1
        simp [hy, hne]
    · have hne : (q₁, y₁, S₁) ≠ (q₂, y₂, S₂) := fun heq =>
        h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
      simp [h, hne]

private noncomputable def parBobStrat (N : ℕ) :
    CheatingBob (protocolASRParallel N) (UntestedIdx N → Bool) :=
  let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
  CheatingBob.ofFintype (protocolASRParallel N) (QReg N × (Fin N → Bool) × TestSubset N)
    (parBobInit N) (norm_parBobInit N) (parBobU N) (parBobU_mem N) (parBobMeas N)

private noncomputable def parYEff (N : ℕ) (j : Fin N) (g : Bool) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun y₁ y₂ =>
    if (∀ i ≠ j, y₁ i = y₂ i) then pureState (pmKet g) (y₁ j) (y₂ j) else 0

private lemma parBobMeas_marg (N : ℕ) (r₀ : UntestedIdx N) (g : Bool)
    (b₁ b₂ : QReg N × (Fin N → Bool) × TestSubset N) :
    (∑ b : UntestedIdx N → Bool, if b r₀ = g then (parBobMeas N).effect b else 0) b₁ b₂ =
    if b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 then
      parYEff N (untestedIndex b₁.2.2 r₀) g b₁.2.1 b₂.2.1
    else 0 := by
  rcases b₁ with ⟨q₁, y₁, S₁⟩
  rcases b₂ with ⟨q₂, y₂, S₂⟩
  simp only [Matrix.sum_apply]
  have hite : ∀ b : UntestedIdx N → Bool,
      (if b r₀ = g then (parBobMeas N).effect b else 0) (q₁, y₁, S₁) (q₂, y₂, S₂) =
      if q₁ = q₂ ∧ S₁ = S₂ then
        if b r₀ = g then parYProdEff N S₁ b y₁ y₂ else 0
      else 0 := fun b => by
    by_cases h : q₁ = q₂ ∧ S₁ = S₂
    · by_cases hb : b r₀ = g
      · simp [h, hb, parBobMeas]
      · simp [h, hb]
    · by_cases hb : b r₀ = g
      · simp [h, hb, parBobMeas]
      · simp [h, hb]
  simp_rw [hite]
  by_cases h : q₁ = q₂ ∧ S₁ = S₂
  · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]
    let eU : (UntestedIdx N → Bool) ≃ (({ r : UntestedIdx N // r ≠ r₀ } → Bool) × Bool) :=
      { toFun := fun b => (fun r => b r.1, b r₀)
        invFun := fun p r => if hr : r = r₀ then p.2 else p.1 ⟨r, hr⟩
        left_inv := fun b => by funext r; by_cases hr : r = r₀ <;> simp [hr]
        right_inv := fun ⟨f, u⟩ => Prod.ext (funext fun ⟨r, hr⟩ => by simp [hr]) (by simp) }
    rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single g]
    · have heq : ∀ fR : { r : UntestedIdx N // r ≠ r₀ } → Bool,
          (if (eU.symm (fR, g)) r₀ = g then parYProdEff N S₁ (eU.symm (fR, g)) y₁ y₂ else 0) =
          (∏ k : Fin (Nat.sqrt N),
            if y₁ (testedIndex S₁ k) = y₂ (testedIndex S₁ k) then (1 : ℂ) else 0) *
          pureState (pmKet g) (y₁ (untestedIndex S₁ r₀)) (y₂ (untestedIndex S₁ r₀)) *
          ∏ r : { r : UntestedIdx N // r ≠ r₀ },
            pureState (pmKet (fR r)) (y₁ (untestedIndex S₁ r.1)) (y₂ (untestedIndex S₁ r.1)) := by
        intro fR
        have h0 : (eU.symm (fR, g)) r₀ = g := by simp [eU]
        simp only [h0, ↓reduceIte, parYProdEff, Matrix.of_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), h0]
        let emb : { r : UntestedIdx N // r ≠ r₀ } ≃
            { r : UntestedIdx N // r ∈ Finset.univ.erase r₀ } :=
          { toFun := fun ⟨r, hr⟩ => ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
            invFun := fun ⟨r, hr⟩ => ⟨r, (Finset.mem_erase.mp hr).1⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hprod_er :
            (∏ r ∈ Finset.univ.erase r₀, pureState (pmKet ((eU.symm (fR, g)) r))
              (y₁ (untestedIndex S₁ r)) (y₂ (untestedIndex S₁ r))) =
            ∏ r : { r : UntestedIdx N // r ≠ r₀ },
              pureState (pmKet (fR r))
                (y₁ (untestedIndex S₁ r.1)) (y₂ (untestedIndex S₁ r.1)) := by
          rw [← Finset.prod_attach (Finset.univ.erase r₀), ← Equiv.prod_comp emb.symm]
          refine Finset.prod_congr rfl fun ⟨r, hr⟩ _ => ?_
          have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
          simp [emb, eU, hne]
        rw [hprod_er]; ring
      simp_rw [heq, ← Finset.mul_sum]
      have hsum_rest :
          (∑ fR : { r : UntestedIdx N // r ≠ r₀ } → Bool,
            ∏ r : { r : UntestedIdx N // r ≠ r₀ },
              pureState (pmKet (fR r))
                (y₁ (untestedIndex S₁ r.1)) (y₂ (untestedIndex S₁ r.1))) =
          ∏ r : { r : UntestedIdx N // r ≠ r₀ },
            if y₁ (untestedIndex S₁ r.1) = y₂ (untestedIndex S₁ r.1) then (1 : ℂ) else 0 := by
        rw [← Fintype.prod_sum (fun (r : { r : UntestedIdx N // r ≠ r₀ }) (u : Bool) =>
          pureState (pmKet u) (y₁ (untestedIndex S₁ r.1)) (y₂ (untestedIndex S₁ r.1)))]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [Fintype.sum_bool]
        have h1 := congrFun (congrFun pm_pureState_sum
          (y₁ (untestedIndex S₁ r.1))) (y₂ (untestedIndex S₁ r.1))
        rw [add_comm] at h1
        simpa [Matrix.add_apply, Matrix.one_apply] using h1
      rw [hsum_rest]
      simp only [parYEff, Matrix.of_apply]
      by_cases hall : ∀ i ≠ untestedIndex S₁ r₀, y₁ i = y₂ i
      · simp only [eq_true hall, ↓reduceIte]
        have hk1 : (∏ k : Fin (Nat.sqrt N),
            if y₁ (testedIndex S₁ k) = y₂ (testedIndex S₁ k) then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun k _ => by
            rw [hall _ (testedIndex_ne_untestedIndex S₁ k r₀)]; simp
        have hr1 : (∏ r : { r : UntestedIdx N // r ≠ r₀ },
            if y₁ (untestedIndex S₁ r.1) = y₂ (untestedIndex S₁ r.1) then (1 : ℂ) else 0) = 1 :=
          Finset.prod_eq_one fun r _ => by
            have hne : untestedIndex S₁ r.1 ≠ untestedIndex S₁ r₀ := fun heq =>
              r.2 ((untestedIndex S₁).injective heq)
            rw [hall _ hne]; simp
        rw [hk1, hr1, one_mul, mul_one]
      · simp only [eq_false hall, ↓reduceIte]
        have hex : ∃ i : Fin N, i ≠ untestedIndex S₁ r₀ ∧ y₁ i ≠ y₂ i := by
          by_contra hnone; push Not at hnone; exact hall hnone
        rcases hex with ⟨i₀, hi₀_ne, hi₀_diff⟩
        cases hsp : (splitTestEquiv S₁).symm i₀ with
        | inl k₀ =>
          have hk₀ : testedIndex S₁ k₀ = i₀ := by
            have := congrArg (splitTestEquiv S₁) hsp; simpa using this.symm
          have h0 : (∏ k : Fin (Nat.sqrt N),
              if y₁ (testedIndex S₁ k) = y₂ (testedIndex S₁ k) then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀, hi₀_diff])
          rw [h0, zero_mul, zero_mul]
        | inr r₁ =>
          have hr₁ : untestedIndex S₁ r₁ = i₀ := by
            have := congrArg (splitTestEquiv S₁) hsp; simpa using this.symm
          have hne : r₁ ≠ r₀ := fun heq => hi₀_ne (by rw [← hr₁, heq])
          have h0 : (∏ r : { r : UntestedIdx N // r ≠ r₀ },
              if y₁ (untestedIndex S₁ r.1) = y₂ (untestedIndex S₁ r.1) then (1 : ℂ) else 0) =
              0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨r₁, hne⟩) (by simp [hr₁, hi₀_diff])
          rw [h0, mul_zero]
    · intro u _ hne
      refine Finset.sum_eq_zero fun fR _ => by simp [eU, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp [h]

private noncomputable def parBobPsiF (N : ℕ) :
    EuclideanSpace ℂ
      (ASRAParallel N × (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N)) :=
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  let uA : Fin 3 → Matrix (ASRAParallel N × ASRMsgParallel N)
      (ASRAParallel N × ASRMsgParallel N) ℂ := (protocolASRParallel N).unitaryA
  runRounds 3 uA (parBobU N)
    (prodState (asrParallelInitA N) (prodState (basisKet (defaultASRMsgParallel N)) (parBobInit N)))

private lemma parBobPsiF_apply (N : ℕ) (a : ASRAParallel N) (m : ASRMsgParallel N)
    (b : QReg N × (Fin N → Bool) × TestSubset N) :
    (parBobPsiF N).ofLp (a, m, b) =
      if a.2.2 = (fun k => (false, b.2.1 (testedIndex a.2.1 k)), fun _ => false) ∧
         m = (fun _ => (false, false), a.2.1, (fun _ => (false, false), fun _ => false)) ∧
         b.1 = (fun _ => (false, false)) ∧ b.2.2 = a.2.1 then
        ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
          (prodKet (fun i => asrPsi (false, b.2.1 i))).ofLp a.1
      else 0 := by
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  let _ : DecidableEq (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N) :=
    @instDecidableEqProd _ _ (Classical.decEq (ASRMsgParallel N)) inferInstance
  let uA : Fin 3 → Matrix (ASRAParallel N × ASRMsgParallel N)
      (ASRAParallel N × ASRMsgParallel N) ℂ := (protocolASRParallel N).unitaryA
  rcases a with ⟨qA, SA, ⟨xSA, pA⟩⟩
  rcases m with ⟨qM, SM, ⟨xSM, pM⟩⟩
  rcases b with ⟨qB, yB, SB⟩
  dsimp only [parBobPsiF]
  change (runRounds 3 uA (parBobU N) (prodState (asrParallelInitA N)
    (prodState (basisKet (defaultASRMsgParallel N)) (parBobInit N)))).ofLp
      ((qA, SA, xSA, pA), (qM, SM, xSM, pM), qB, yB, SB) = _
  rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
  have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
  have huA0 : uA 0 = 1 := by
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
    simp only [uA, protocolASRParallel_unitaryA, ↓reduceIte, Matrix.one_apply]
  have huA1 : uA 1 = permUnitary (asrParallelAliceEquiv1 N) := by
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
    simp only [uA, protocolASRParallel_unitaryA, h10, ↓reduceIte]
  have huA2 : uA (Fin.last 2) =
      permUnitary (asrParallelAliceEquiv2 N) := by
    ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
    simp only [uA, protocolASRParallel_unitaryA, show (Fin.last 2 : Fin 3) ≠ 0 by decide,
      show (Fin.last 2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
  have huB0 : parBobU N 0 = permUnitary (parBobEq0 N) := by simp [parBobU]
  have huB1 : parBobU N 1 = permUnitary (parBobEq1 N) := by simp [parBobU, h10]
  have huB2 : parBobU N (Fin.last 2) = 1 := by simp [parBobU]
  rw [h11, h00, huA0, huA1, huA2, huB0, huB1, huB2]
  simp only [liftA_one, liftB_one, applyMat_one]
  rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
    applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
  simp only [asrParallelAliceEquiv2_symm_apply, parBobEq1, asrParallelAliceEquiv1_symm_apply,
    parBobEq0, Equiv.coe_fn_symm_mk, prodState_apply, asrParallelInitA_apply, basisKet_apply,
    defaultASRMsgParallel_eq, parBobInit, prodKet_apply]
  have hx0 : ∀ a b : TestAnn N, xorTestAnn a b = (fun _ => (false, false)) ↔ a = b := by
    intro a b; constructor
    · intro h; funext k; have hk := congrFun h k
      simp only [xorTestAnn_apply, Prod.mk.injEq] at hk
      exact Prod.ext (by cases h1 : (a k).1 <;> cases h2 : (b k).1 <;> simp_all)
        (by cases h1 : (a k).2 <;> cases h2 : (b k).2 <;> simp_all)
    · intro h; subst h; funext k; simp [xorTestAnn_apply]
  have hsw : ∀ u v : TestSubset N,
      Equiv.swap (defaultTestSubset N) u v = defaultTestSubset N ↔ v = u := by
    intro u v; constructor
    · intro h; have := congrArg (Equiv.swap (defaultTestSubset N) u) h; simpa using this
    · intro h; subst h; simp
  by_cases hc : (xSA, pA) = (fun k => (false, yB (testedIndex SA k)), fun _ => false) ∧
      (qM, SM, xSM, pM) =
        (fun _ => (false, false), SA, (fun _ => (false, false), fun _ => false)) ∧
      qB = (fun _ => (false, false)) ∧ SB = SA
  · rcases hc with ⟨h1, h2, h3, h4⟩
    rcases Prod.mk.inj h1 with ⟨hx, hp⟩
    rcases Prod.mk.inj h2 with ⟨hqM, h2'⟩
    rcases Prod.mk.inj h2' with ⟨hSM, h2''⟩
    rcases Prod.mk.inj h2'' with ⟨hxSM, hpM⟩
    subst hx hp hqM hSM hxSM hpM h3 h4
    rw [(hx0 (fun k => (false, yB (testedIndex SB k))) _).mpr rfl]
    simp only [and_self, ite_true, one_mul, Equiv.swap_apply_right]
    ring
  · simp only [hc, ite_false]
    by_cases hA : qM = (fun _ => (false, false)) ∧
        (xSM, pM) = ((fun _ => (false, false)), fun _ => false)
    · by_cases hM : qB = (fun _ => (false, false)) ∧
          Equiv.swap (defaultTestSubset N) SA SM = defaultTestSubset N ∧
          (xorTestAnn xSA (fun k => (false, yB (testedIndex SM k))), pA) =
            (fun _ => (false, false), fun _ => false)
      · by_cases hB : Equiv.swap (defaultTestSubset N) SM SB = defaultTestSubset N
        · exfalso
          rcases hA with ⟨hqM, hxm⟩; rcases Prod.mk.inj hxm with ⟨hxSM, hpM⟩
          rcases hM with ⟨hqB, hS1, hxp⟩; rcases Prod.mk.inj hxp with ⟨hx1, hp1⟩
          have hSM : SM = SA := (hsw SA SM).mp hS1
          have hSB : SB = SM := (hsw SM SB).mp hB
          subst hSM
          exact hc ⟨Prod.ext ((hx0 _ _).mp hx1) hp1,
            Prod.ext hqM (Prod.ext rfl (Prod.ext hxSM hpM)), hqB, hSB⟩
        · simp [hB]
      · have hM' : ¬ (qB, Equiv.swap (defaultTestSubset N) SA SM,
            xorTestAnn xSA (fun k => (false, yB (testedIndex SM k))), pA) =
            (fun _ => (false, false), defaultTestSubset N,
              (fun _ => (false, false), fun _ => false)) := by
          intro heq; rcases Prod.mk.inj heq with ⟨a, b⟩; rcases Prod.mk.inj b with ⟨c, d⟩
          exact hM ⟨a, c, d⟩
        simp [hM']
    · have hA' : ¬ (qM = (fun _ => (false, false)) ∧
          xSM = (fun _ => (false, false)) ∧ pM = fun _ => false) := fun ⟨hq, hx, hp⟩ =>
        hA ⟨hq, Prod.ext hx hp⟩
      simp [hA']

private lemma parBobSingleExpect (g : Bool) :
    (2⁻¹ : ℂ) * ∑ y₁ : Bool, ∑ y₂ : Bool,
      (star (asrPsi (false, y₁)).ofLp ⬝ᵥ
        ((if g then asrSiteEffect false none
          else asrSiteEffect false (some false) + asrSiteEffect false (some true)) *ᵥ
          (asrPsi (false, y₂)).ofLp)) *
      pureState (pmKet g) y₁ y₂ =
    if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsite := asrSiteEffect_assert_eq false
  have hE : (if g then asrSiteEffect false none
      else asrSiteEffect false (some false) + asrSiteEffect false (some true)) =
      (2⁻¹ : ℂ) • (1 : Matrix QubitPair QubitPair ℂ) +
        (if g then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ)) • asrZXOp := by
    cases g
    · simpa using hsite.1
    · simpa using hsite.2
  rw [hE]
  have hdot_id : ∀ y₁ y₂ : Bool,
      star (asrPsi (false, y₁)).ofLp ⬝ᵥ
        ((1 : Matrix QubitPair QubitPair ℂ) *ᵥ (asrPsi (false, y₂)).ofLp) =
      if y₁ = y₂ then (1 : ℂ) else (2⁻¹ : ℂ) := by
    intro y₁ y₂
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, asrPsi_apply]
    cases y₁ <;> cases y₂ <;> simp; norm_num
  have hdot_zx : ∀ y₁ y₂ : Bool,
      star (asrPsi (false, y₁)).ofLp ⬝ᵥ (asrZXOp *ᵥ (asrPsi (false, y₂)).ofLp) =
      if y₁ = y₂ then (0 : ℂ) else (2⁻¹ : ℂ) := by
    intro y₁ y₂
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
      asrPsi_apply, asrZXOp_apply]
    cases y₁ <;> cases y₂ <;> simp
  have hterm : ∀ y₁ y₂ : Bool,
      star (asrPsi (false, y₁)).ofLp ⬝ᵥ
        (((2⁻¹ : ℂ) • (1 : Matrix QubitPair QubitPair ℂ) +
          (if g then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ)) • asrZXOp) *ᵥ (asrPsi (false, y₂)).ofLp) =
      (2⁻¹ : ℂ) * (if y₁ = y₂ then (1 : ℂ) else (2⁻¹ : ℂ)) +
      (if g then (-2⁻¹ : ℂ) else (2⁻¹ : ℂ)) * (if y₁ = y₂ then (0 : ℂ) else (2⁻¹ : ℂ)) := by
    intro y₁ y₂
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      hdot_id, hdot_zx, smul_eq_mul, smul_eq_mul]
  simp_rw [hterm]
  simp only [Fintype.sum_bool, pureState_apply, pmKet_apply]
  cases g <;> (simp [hst, hmul]; norm_num)

private noncomputable def parMsgOne (N : ℕ) :
    Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ :=
  let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
  1

private noncomputable def parBobPA (N : ℕ) (r₀ : UntestedIdx N) (g : Bool) :
    Matrix (ASRAParallel N) (ASRAParallel N) ℂ :=
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  if g then
    ∑ f : UntestedIdx N → Option Bool,
      if f r₀ = none then (asrParallelMeasA N).effect (some f) else 0
  else
    ∑ f : UntestedIdx N → Option Bool,
      if f r₀ = some false ∨ f r₀ = some true then (asrParallelMeasA N).effect (some f) else 0

private noncomputable def parBobPB (N : ℕ) (r₀ : UntestedIdx N) (g : Bool) :
    Matrix (QReg N × (Fin N → Bool) × TestSubset N)
      (QReg N × (Fin N → Bool) × TestSubset N) ℂ :=
  ∑ b : UntestedIdx N → Bool, if b r₀ = g then (parBobMeas N).effect b else 0

private lemma parBobEvalG (N : ℕ) (hN : 2 ≤ N) (r₀ : UntestedIdx N) (g : Bool) :
    ((parBobPA N r₀ g ⊗ₖ (parMsgOne N ⊗ₖ parBobPB N r₀ g)) *
      pureState (parBobPsiF N)).trace =
    if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  have hcardS_pos : (0 : ℝ) < (Fintype.card (TestSubset N) : ℝ) := by
    exact_mod_cast card_testSubset_pos N
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcA : ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) =
      ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt hcardS_pos)]
  have hc2 : ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt h2pos)]
  let C : ℂ := ((Fintype.card (TestSubset N) : ℝ) : ℂ)⁻¹ * (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹
  dsimp only [parBobPA, parMsgOne, parBobPB]
  let eff (S : TestSubset N) (xp : TestAnn N × (UntestedIdx N → Bool)) :
      Matrix (QReg N) (QReg N) ℂ :=
    asrPassAndSite S r₀ xp.1
      (if g then asrSiteEffect (xp.2 r₀) none
        else asrSiteEffect (xp.2 r₀) (some false) + asrSiteEffect (xp.2 r₀) (some true))
  let P_A : Matrix (ASRAParallel N) (ASRAParallel N) ℂ :=
    if g then
      ∑ f : UntestedIdx N → Option Bool,
        if f r₀ = none then (asrParallelMeasA N).effect (some f) else 0
    else
      ∑ f : UntestedIdx N → Option Bool,
        if f r₀ = some false ∨ f r₀ = some true then (asrParallelMeasA N).effect (some f) else 0
  let P_B : Matrix (QReg N × (Fin N → Bool) × TestSubset N)
      (QReg N × (Fin N → Bool) × TestSubset N) ℂ :=
    ∑ b : UntestedIdx N → Bool, if b r₀ = g then (parBobMeas N).effect b else 0
  have hPA_eq : ∀ a₁ a₂ : ASRAParallel N,
      P_A a₁ a₂ = if a₁.2 = a₂.2 then eff a₁.2.1 a₁.2.2 a₁.1 a₂.1 else 0 := by
    intro ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
    dsimp only [P_A, eff]
    have hsingle_o : ∀ o : Option Bool,
        (∑ f : UntestedIdx N → Option Bool,
          if f r₀ = o then (asrParallelMeasA N).effect (some f) else 0) (q₁, c₁) (q₂, c₂) =
        if c₁ = c₂ then
          asrPassAndSite c₁.1 r₀ c₁.2.1 (asrSiteEffect (c₁.2.2 r₀) o) q₁ q₂
        else 0 := by
      intro o
      simp only [Matrix.sum_apply]
      have h1 : ∀ f : UntestedIdx N → Option Bool,
          (if f r₀ = o then (asrParallelMeasA N).effect (some f) else 0) (q₁, c₁) (q₂, c₂) =
          if c₁ = c₂ then
            (if f r₀ = o then asrParallelPassEffect c₁.1 c₁.2.1 c₁.2.2 f else 0) q₁ q₂
          else 0 := fun f => by
        by_cases h : c₁ = c₂
        · subst h; simp only [ite_true]
          by_cases hf : f r₀ = o
          · simp only [hf, ite_true, asrParallelMeasA_effect_apply]; rfl
          · simp [hf]
        · by_cases hf : f r₀ = o
          · simp only [hf, ite_true, asrParallelMeasA_effect_apply]; simp [h]
          · simp [hf, h]
      simp_rw [h1]
      by_cases h : c₁ = c₂
      · subst h; simp only [ite_true, ← Matrix.sum_apply, asrParallelPassEffect_sum_single]
      · simp [h]
    cases g
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsplit_f :
          (∑ f : UntestedIdx N → Option Bool,
            if f r₀ = some false ∨ f r₀ = some true then (asrParallelMeasA N).effect (some f)
            else 0) (q₁, c₁) (q₂, c₂) =
          (∑ f : UntestedIdx N → Option Bool,
            if f r₀ = some false then (asrParallelMeasA N).effect (some f) else 0)
              (q₁, c₁) (q₂, c₂) +
          (∑ f : UntestedIdx N → Option Bool,
            if f r₀ = some true then (asrParallelMeasA N).effect (some f) else 0)
              (q₁, c₁) (q₂, c₂) := by
        simp only [Matrix.sum_apply]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        cases f r₀ with
        | none => simp
        | some b => cases b <;> simp
      rw [hsplit_f, hsingle_o (some false), hsingle_o (some true)]
      by_cases h : c₁ = c₂
      · subst h; simp only [ite_true, ← Matrix.add_apply]
        refine congrFun (congrFun ?_ q₁) q₂
        ext u₁ u₂
        simp only [Matrix.add_apply, asrPassAndSite_eq, tensorMat_apply]
        let j := untestedIndex c₁.1 r₀
        have hj : j ∉ c₁.1.1 := untestedIndex_notMem c₁.1 r₀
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
          simp only [hj, ↓reduceDIte, ↓reduceIte]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := Finset.ne_of_mem_erase hi
          by_cases h1 : i ∈ c₁.1.1 <;> simp [h1, hne]
        rw [hspl _, hspl _, hspl _]
        simp only [Matrix.add_apply]; ring
      · simp [h]
    · simp only [↓reduceIte, hsingle_o none]
  have hPB_eq : ∀ b₁ b₂ : QReg N × (Fin N → Bool) × TestSubset N,
      P_B b₁ b₂ =
        if b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 then
          parYEff N (untestedIndex b₁.2.2 r₀) g b₁.2.1 b₂.2.1
        else 0 := fun b₁ b₂ => parBobMeas_marg N r₀ g b₁ b₂
  rw [trace_mul_pureState]
  simp only [dotProduct, mulVec, Pi.star_apply]
  let e : (ASRAParallel N × (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N)) ≃
      ((TestSubset N × (Fin N → Bool) × QReg N) ×
        ((TestAnn N × (UntestedIdx N → Bool)) × ASRMsgParallel N × QReg N × TestSubset N)) :=
    { toFun := fun ⟨⟨q₁, S, xp⟩, m, ⟨qB, y, SB⟩⟩ => ((S, y, q₁), (xp, m, qB, SB))
      invFun := fun ⟨⟨S, y, q₁⟩, ⟨xp, m, qB, SB⟩⟩ => ((q₁, S, xp), m, (qB, y, SB))
      left_inv := fun ⟨⟨_, _, _⟩, _, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hfix1 : ∀ u : TestSubset N × (Fin N → Bool) × QReg N,
      (∑ v : (TestAnn N × (UntestedIdx N → Bool)) × ASRMsgParallel N × QReg N × TestSubset N,
        star ((parBobPsiF N).ofLp (e.symm (u, v))) *
          ∑ z : ASRAParallel N × (ASRMsgParallel N × QReg N × (Fin N → Bool) × TestSubset N),
            (P_A ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B))
              (e.symm (u, v)) z * (parBobPsiF N).ofLp z) =
      C * ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
        if (∀ i ≠ untestedIndex u.1 r₀, u.2.1 i = y₂ i) then
          (star ((prodKet (fun i => asrPsi (false, u.2.1 i))).ofLp u.2.2) *
            (eff u.1 (fun k => (false, u.2.1 (testedIndex u.1 k)), fun _ => false) u.2.2 q₂ *
              (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
            pureState (pmKet g) (u.2.1 (untestedIndex u.1 r₀)) (y₂ (untestedIndex u.1 r₀))
        else 0 := by
    intro ⟨S, y₁, q₁⟩
    let v₀ : (TestAnn N × (UntestedIdx N → Bool)) × ASRMsgParallel N × QReg N × TestSubset N :=
      ((fun k => (false, y₁ (testedIndex S k)), fun _ => false),
       (fun _ => (false, false), S, (fun _ => (false, false), fun _ => false)),
       (fun _ => (false, false)), S)
    rw [Finset.sum_eq_single v₀]
    · simp only [e, Equiv.coe_fn_symm_mk]
      rw [parBobPsiF_apply N (q₁, S, v₀.1) v₀.2.1 (v₀.2.2.1, y₁, v₀.2.2.2)]
      have hv₀_ok : v₀.1 = (fun k => (false, y₁ (testedIndex S k)), fun _ => false) ∧
          v₀.2.1 = (fun _ => (false, false), S,
            (fun _ => (false, false), fun _ => false)) ∧
          v₀.2.2.1 = (fun _ => (false, false)) ∧ v₀.2.2.2 = S := ⟨rfl, rfl, rfl, rfl⟩
      simp only [hv₀_ok, and_self, ite_true]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hinnerZ : ∀ u₂ : TestSubset N × (Fin N → Bool) × QReg N,
          (∑ v₂ : (TestAnn N × (UntestedIdx N → Bool)) ×
              ASRMsgParallel N × QReg N × TestSubset N,
            (P_A ⊗ₖ ((1 : Matrix (ASRMsgParallel N) (ASRMsgParallel N) ℂ) ⊗ₖ P_B))
              ((q₁, S, v₀.1), v₀.2.1, (v₀.2.2.1, y₁, v₀.2.2.2)) (e.symm (u₂, v₂)) *
            (parBobPsiF N).ofLp (e.symm (u₂, v₂))) =
          if u₂.1 = S ∧ (∀ i ≠ untestedIndex S r₀, y₁ i = u₂.2.1 i) then
            ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
            (eff S v₀.1 q₁ u₂.2.2 *
              (prodKet (fun i => asrPsi (false, u₂.2.1 i))).ofLp u₂.2.2) *
            pureState (pmKet g) (y₁ (untestedIndex S r₀)) (u₂.2.1 (untestedIndex S r₀))
          else 0 := by
        intro ⟨S₂, y₂, q₂⟩
        by_cases hu : S₂ = S ∧ (∀ i ≠ untestedIndex S r₀, y₁ i = y₂ i)
        · rcases hu with ⟨hS2, hy_eq⟩
          subst S₂
          have hu_eq : S = S ∧ (∀ i ≠ untestedIndex S r₀, y₁ i = y₂ i) := ⟨rfl, hy_eq⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hu_eq)]
          have hxS_eq : (fun k => (false, y₂ (testedIndex S k))) =
              (fun k => (false, y₁ (testedIndex S k))) := by
            funext k; congr 1
            exact (hy_eq (testedIndex S k) (testedIndex_ne_untestedIndex S k r₀)).symm
          rw [Finset.sum_eq_single v₀]
          · simp only [e, Equiv.coe_fn_symm_mk, kroneckerMap_apply, hPA_eq, Matrix.one_apply,
              hPB_eq, parYEff, Matrix.of_apply]
            rw [parBobPsiF_apply N (q₂, S, v₀.1) v₀.2.1 (v₀.2.2.1, y₂, v₀.2.2.2)]
            dsimp only [v₀]
            rw [hxS_eq, ite_eq_left_of_eq_true _ _ (eq_true hy_eq)]
            simp only [and_self, ↓reduceIte, one_mul]
            ring
          · intro ⟨w1, w2, w3, w4⟩ _ hne
            simp only [e, Equiv.coe_fn_symm_mk, kroneckerMap_apply, hPA_eq, Matrix.one_apply,
              hPB_eq]
            have hnot : ¬ (w1 = v₀.1 ∧ w2 = v₀.2.1 ∧ w3 = v₀.2.2.1 ∧ w4 = v₀.2.2.2) := by
              rintro ⟨a, b, c, d⟩; exact hne (Prod.ext a (Prod.ext b (Prod.ext c d)))
            by_cases h1 : w1 = v₀.1
            · by_cases h2 : w2 = v₀.2.1
              · by_cases h3 : w3 = v₀.2.2.1
                · have h4 : v₀.2.2.2 ≠ w4 := fun h4 => hnot ⟨h1, h2, h3, h4.symm⟩
                  simp [h4]
                · have h3' : v₀.2.2.1 ≠ w3 := Ne.symm h3; simp [h3']
              · have h2' : v₀.2.1 ≠ w2 := Ne.symm h2; simp [h2']
            · have h1' : (S, v₀.1) ≠ (S, w1) := fun heq => h1 (Prod.mk.inj heq).2.symm
              simp [h1']
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [eq_false hu, ↓reduceIte]
          refine Finset.sum_eq_zero fun ⟨w1, w2, w3, w4⟩ _ => ?_
          simp only [e, Equiv.coe_fn_symm_mk, kroneckerMap_apply, hPA_eq, Matrix.one_apply,
            hPB_eq, parYEff, Matrix.of_apply]
          by_cases hS : S = S₂
          · subst hS
            have hny : ¬ ∀ i ≠ untestedIndex S r₀, y₁ i = y₂ i := fun hy => hu ⟨rfl, hy⟩
            simp [v₀, eq_false hny]
          · have hne : (S, v₀.1) ≠ (S₂, w1) := fun heq => hS (Prod.mk.inj heq).1
            simp [hne]
      trans (star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
            ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
            (prodKet fun i => asrPsi (false, y₁ i)).ofLp q₁) *
          ∑ u₂ : TestSubset N × (Fin N → Bool) × QReg N,
            if u₂.1 = S ∧ (∀ i ≠ untestedIndex S r₀, y₁ i = u₂.2.1 i) then
              ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (eff S v₀.1 q₁ u₂.2.2 *
                (prodKet (fun i => asrPsi (false, u₂.2.1 i))).ofLp u₂.2.2) *
              pureState (pmKet g) (y₁ (untestedIndex S r₀)) (u₂.2.1 (untestedIndex S r₀))
            else 0)
      · congr 1; exact Finset.sum_congr rfl fun u₂ _ => hinnerZ u₂
      rw [Fintype.sum_prod_type (α₁ := TestSubset N)]
      rw [Finset.sum_eq_single S]
      · simp only [true_and]
        rw [Fintype.sum_prod_type (α₁ := Fin N → Bool), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        by_cases hy : ∀ i ≠ untestedIndex S r₀, y₁ i = y₂ i
        · simp only [eq_true hy, ↓reduceIte, star_mul]
          dsimp only [C, v₀]
          calc star ((prodKet fun i => asrPsi (false, y₁ i)).ofLp q₁) *
                (star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                  star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹)) *
                ((((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) *
                  (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                  (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) q₁ q₂ *
                    (prodKet fun i => asrPsi (false, y₂ i)).ofLp q₂) *
                  pureState (pmKet g) (y₁ (untestedIndex S r₀)) (y₂ (untestedIndex S r₀)))
              = ((((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹) *
                  star (((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹)) *
                ((((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                  star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)) *
                ((star ((prodKet fun i => asrPsi (false, y₁ i)).ofLp q₁) *
                  (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) q₁ q₂ *
                    (prodKet fun i => asrPsi (false, y₂ i)).ofLp q₂)) *
                  pureState (pmKet g) (y₁ (untestedIndex S r₀)) (y₂ (untestedIndex S r₀))) := by
                ring
            _ = _ := by rw [hcA, hc2, mul_assoc]
        · simp only [eq_false hy, ↓reduceIte, mul_zero]
      · intro S₂ _ hne
        refine Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro ⟨w1, w2, w3, w4⟩ _ hne
      simp only [e, Equiv.coe_fn_symm_mk]
      rw [parBobPsiF_apply N (q₁, S, w1) w2 (w3, y₁, w4)]
      have hnot : ¬ (w1 = v₀.1 ∧ w2 = v₀.2.1 ∧ w3 = v₀.2.2.1 ∧ w4 = v₀.2.2.2) := by
        rintro ⟨a, b, c, d⟩; exact hne (Prod.ext a (Prod.ext b (Prod.ext c d)))
      simp [hnot, v₀]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  trans (∑ u : TestSubset N × (Fin N → Bool) × QReg N,
      C * ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
        if (∀ i ≠ untestedIndex u.1 r₀, u.2.1 i = y₂ i) then
          (star ((prodKet (fun i => asrPsi (false, u.2.1 i))).ofLp u.2.2) *
            (eff u.1 (fun k => (false, u.2.1 (testedIndex u.1 k)), fun _ => false) u.2.2 q₂ *
              (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
            pureState (pmKet g) (u.2.1 (untestedIndex u.1 r₀)) (y₂ (untestedIndex u.1 r₀))
        else 0)
  · exact Finset.sum_congr rfl fun u _ => hfix1 u
  rw [← Finset.mul_sum, Fintype.sum_prod_type (α₁ := TestSubset N)]
  simp_rw [Fintype.sum_prod_type (α₁ := Fin N → Bool)]
  have hS_val : ∀ S : TestSubset N,
      (∑ y₁ : Fin N → Bool, ∑ q₁ : QReg N, ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
        if (∀ i ≠ untestedIndex S r₀, y₁ i = y₂ i) then
          (star ((prodKet (fun i => asrPsi (false, y₁ i))).ofLp q₁) *
            (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) q₁ q₂ *
              (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
            pureState (pmKet g) (y₁ (untestedIndex S r₀)) (y₂ (untestedIndex S r₀))
        else 0) =
      (((2 : ℝ) ^ N : ℝ) : ℂ) * (if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ)) := by
    intro S
    let j := untestedIndex S r₀
    have hswap : ∀ y₁ : Fin N → Bool,
        (∑ q₁ : QReg N, ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
          if (∀ i ≠ j, y₁ i = y₂ i) then
            (star ((prodKet (fun i => asrPsi (false, y₁ i))).ofLp q₁) *
              (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) q₁ q₂ *
                (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
              pureState (pmKet g) (y₁ j) (y₂ j)
          else 0) =
        ∑ y₂ : Fin N → Bool,
          if (∀ i ≠ j, y₁ i = y₂ i) then
            (star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
              (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) *ᵥ
                (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
              pureState (pmKet g) (y₁ j) (y₂ j)
          else 0 := by
      intro y₁; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      by_cases hy : ∀ i ≠ j, y₁ i = y₂ i
      · simp only [eq_true hy, ↓reduceIte, dotProduct, mulVec, Pi.star_apply, Finset.sum_mul,
          Finset.mul_sum]
      · simp only [eq_false hy, ↓reduceIte, Finset.sum_const_zero]
    trans (∑ y₁ : Fin N → Bool, ∑ y₂ : Fin N → Bool,
        if (∀ i ≠ j, y₁ i = y₂ i) then
          (star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
            (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) *ᵥ
              (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
            pureState (pmKet g) (y₁ j) (y₂ j)
        else 0)
    · exact Finset.sum_congr rfl fun y₁ _ => hswap y₁
    have hme : ∀ (y₁ y₂ : Fin N → Bool), (∀ i ≠ j, y₁ i = y₂ i) →
        star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
          (eff S (fun k => (false, y₁ (testedIndex S k)), fun _ => false) *ᵥ
            (prodKet (fun i => asrPsi (false, y₂ i))).ofLp) =
        star (asrPsi (false, y₁ j)).ofLp ⬝ᵥ
          ((if g then asrSiteEffect false none
            else asrSiteEffect false (some false) + asrSiteEffect false (some true)) *ᵥ
            (asrPsi (false, y₂ j)).ofLp) := by
      intro y₁ y₂ hy
      let xS : TestAnn N := fun k => (false, y₁ (testedIndex S k))
      have hfac : ∀ M : Fin N → Matrix QubitPair QubitPair ℂ,
          star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
            (tensorMat M *ᵥ (prodKet (fun i => asrPsi (false, y₂ i))).ofLp) =
          ∏ i : Fin N, star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
            (M i *ᵥ (asrPsi (false, y₂ i)).ofLp) := by
        intro M
        simp only [dotProduct, mulVec, tensorMat_apply, prodKet_apply, Pi.star_apply, star_prod]
        have h1 : ∀ q₁ : QReg N,
            (∏ i : Fin N, star ((asrPsi (false, y₁ i)).ofLp (q₁ i))) *
              ∑ q₂ : QReg N, (∏ i : Fin N, M i (q₁ i) (q₂ i)) *
                ∏ i : Fin N, (asrPsi (false, y₂ i)).ofLp (q₂ i) =
            ∏ i : Fin N, star ((asrPsi (false, y₁ i)).ofLp (q₁ i)) *
              ∑ b : QubitPair, M i (q₁ i) b * (asrPsi (false, y₂ i)).ofLp b := by
          intro q₁; rw [Finset.prod_mul_distrib]; congr 1; rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun q₂ _ => Finset.prod_mul_distrib.symm
        simp_rw [h1]
        exact (Fintype.prod_sum (fun i a =>
          star ((asrPsi (false, y₁ i)).ofLp a) *
            ∑ b : QubitPair, M i a b * (asrPsi (false, y₂ i)).ofLp b)).symm
      have hnorm1 : ∀ i : Fin N,
          star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
            ((1 : Matrix QubitPair QubitPair ℂ) *ᵥ (asrPsi (false, y₁ i)).ofLp) = 1 := by
        intro i; rw [Matrix.one_mulVec]
        have hC := congrArg Complex.ofReal
          (by rw [norm_asrPsi (false, y₁ i), one_pow] : ‖asrPsi (false, y₁ i)‖ ^ 2 = 1)
        rw [EuclideanSpace.norm_sq_eq] at hC; push_cast at hC
        convert hC using 1
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun b _ => by rw [Complex.star_def, Complex.conj_mul']
      have hself : ∀ (i : Fin N) (h : i ∈ S.1),
          star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
            (pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩))) *ᵥ
              (asrPsi (false, y₂ i)).ofLp) = 1 := by
        intro i h
        have hne : i ≠ j := fun heq =>
          untestedIndex_notMem S r₀ (by dsimp only [j] at heq; rwa [← heq])
        rw [← hy i hne]
        have hidx : testedIndex S ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩) = i :=
          congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨i, h⟩)
        have hxeq : xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩) = (false, y₁ i) := by
          dsimp only [xS]; rw [hidx]
        rw [hxeq]
        have hin : star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
              (pureState (asrPsi (false, y₁ i)) *ᵥ (asrPsi (false, y₁ i)).ofLp) =
            (star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ (asrPsi (false, y₁ i)).ofLp) *
              star (star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ (asrPsi (false, y₁ i)).ofLp) := by
          simp only [dotProduct, mulVec, pureState_apply, star_sum, star_mul, Pi.star_apply,
            star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        rw [hin]
        have h1 : star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ (asrPsi (false, y₁ i)).ofLp = 1 := by
          simpa [Matrix.one_mulVec] using hnorm1 i
        rw [h1, star_one, mul_one]
      dsimp only [eff]
      rw [asrPassAndSite_eq, hfac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      dsimp only [j]
      simp only [untestedIndex_notMem S r₀, ↓reduceDIte, ite_true]
      have hrest : ∏ i ∈ Finset.univ.erase j,
          star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
            ((if h : i ∈ S.1 then
                pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
              else if i = j then
                (if g then asrSiteEffect false none
                  else asrSiteEffect false (some false) + asrSiteEffect false (some true))
              else 1) *ᵥ (asrPsi (false, y₂ i)).ofLp) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hne : i ≠ j := Finset.ne_of_mem_erase hi
          by_cases hS : i ∈ S.1
          · simp only [hS, ↓reduceDIte]; exact hself i hS
          · simp only [hS, hne, ↓reduceDIte, ite_false]; rw [← hy i hne]; exact hnorm1 i
      rw [hrest, mul_one]
    let eY : (Fin N → Bool) ≃ (({ i : Fin N // i ≠ j } → Bool) × Bool) :=
      { toFun := fun y => (fun i => y i.1, y j)
        invFun := fun p i => if h : i = j then p.2 else p.1 ⟨i, h⟩
        left_inv := fun y => by funext i; by_cases h : i = j <;> simp [h]
        right_inv := fun ⟨r, v⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
    have hinnerY : ∀ yRest : { i : Fin N // i ≠ j } → Bool,
        (∑ b₁ : Bool, ∑ y₂ : Fin N → Bool,
          if (∀ i ≠ j, eY.symm (yRest, b₁) i = y₂ i) then
            (star (prodKet (fun i => asrPsi (false, eY.symm (yRest, b₁) i))).ofLp ⬝ᵥ
              (eff S (fun k => (false, eY.symm (yRest, b₁) (testedIndex S k)), fun _ => false)
                *ᵥ (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
              pureState (pmKet g) (eY.symm (yRest, b₁) j) (y₂ j)
          else 0) =
        (2 : ℂ) * (if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ)) := by
      intro yRest
      have h1 : ∀ b₁ : Bool,
          (∑ y₂ : Fin N → Bool,
            if (∀ i ≠ j, eY.symm (yRest, b₁) i = y₂ i) then
              (star (prodKet (fun i => asrPsi (false, eY.symm (yRest, b₁) i))).ofLp ⬝ᵥ
                (eff S (fun k => (false, eY.symm (yRest, b₁) (testedIndex S k)), fun _ => false)
                  *ᵥ (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
                pureState (pmKet g) (eY.symm (yRest, b₁) j) (y₂ j)
            else 0) =
          ∑ b₂ : Bool,
            (star (asrPsi (false, b₁)).ofLp ⬝ᵥ
              ((if g then asrSiteEffect false none
                else asrSiteEffect false (some false) + asrSiteEffect false (some true)) *ᵥ
                (asrPsi (false, b₂)).ofLp)) * pureState (pmKet g) b₁ b₂ := by
        intro b₁
        rw [← Equiv.sum_comp eY.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single yRest]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          have hag : ∀ i ≠ j, eY.symm (yRest, b₁) i = eY.symm (yRest, b₂) i := fun i hi => by
            simp [eY, hi]
          have hb1 : eY.symm (yRest, b₁) j = b₁ := by simp [eY]
          have hb2 : eY.symm (yRest, b₂) j = b₂ := by simp [eY]
          simp only [eq_true hag, ↓reduceIte]
          rw [hme _ _ hag, hb1, hb2]
        · intro yRest₂ _ hne
          refine Finset.sum_eq_zero fun b₂ _ => ?_
          have hnot : ¬ ∀ i ≠ j, eY.symm (yRest, b₁) i = eY.symm (yRest₂, b₂) i := by
            intro hall; apply hne; funext ⟨i, hi⟩
            have h := hall i hi; simp [eY, hi] at h; exact h.symm
          simp only [eq_false hnot, ↓reduceIte]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h1]
      have hs := parBobSingleExpect g
      linear_combination 2 * hs
    simp_rw [hinnerY]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have h2N : (2 : ℂ) ^ N = (2 : ℂ) ^ (N - 1) * 2 := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ]
    rw [h2N]; ring
  simp_rw [hS_val]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [C]
  have hcard_ne : (Fintype.card (TestSubset N) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (card_testSubset_pos N)
  have h2N_ne : ((2 : ℂ) ^ N) ≠ 0 := by positivity
  cases g <;> (push_cast; field_simp [hcard_ne, h2N_ne])

/-- For every `N ≥ 2`, cheating Bob can achieve average per-instance success probability `3/4`
in parallel Protocol 4 by entangling each two-qubit pair with a private qubit in
`(1/√2)(|00⟩|0⟩ + |++⟩|1⟩)`, honestly revealing `|00⟩` or `|++⟩` on all tested sites `S`
(passing with probability `1`), announcing `p_r = false` for every untested site `r`, and
measuring his private qubits at all untested sites `r` in the `{|+⟩, |-⟩}` basis. -/
theorem protocolASRParallel_bobCheatingProb_ge (N : ℕ) (hN : 2 ≤ N) :
    3 / 4 ≤ asrParallelBobCheatingProb N hN := by
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  have hinst : ∀ r₀ : UntestedIdx N,
      asrParallelBobInstanceProb N r₀ (parBobStrat N) = 3 / 4 := by
    intro r₀
    rw [asrParallelBobInstanceProb_eq]
    have hsplit :
        (∑ f : UntestedIdx N → Option Bool, ∑ b : UntestedIdx N → Bool,
          if b r₀ = assertBit (f r₀) then
            (protocolASRParallel N).bobCheatProb (parBobStrat N) (some f) b
          else 0) =
        (∑ f : UntestedIdx N → Option Bool, if f r₀ = none then
          ∑ b : UntestedIdx N → Bool, if b r₀ = true then
            (protocolASRParallel N).bobCheatProb (parBobStrat N) (some f) b else 0 else 0) +
        (∑ f : UntestedIdx N → Option Bool, if f r₀ = some false ∨ f r₀ = some true then
          ∑ b : UntestedIdx N → Bool, if b r₀ = false then
            (protocolASRParallel N).bobCheatProb (parBobStrat N) (some f) b else 0 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      cases f r₀ with
      | none =>
        simp only [↓reduceIte, reduceCtorEq, or_self, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b r₀ = true <;> simp [hb, assertBit_none]
      | some v =>
        cases v
        · simp only [↓reduceIte, reduceCtorEq, zero_add]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b r₀ = false <;> simp [hb, assertBit_some]
        · simp only [↓reduceIte, reduceCtorEq, zero_add]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b r₀ = false <;> simp [hb, assertBit_some]
    rw [hsplit]
    have hprob_eq : ∀ f b,
        (protocolASRParallel N).bobCheatProb (parBobStrat N) (some f) b =
        (((asrParallelMeasA N).effect (some f) ⊗ₖ
          (parMsgOne N ⊗ₖ (parBobMeas N).effect b)) *
          pureState (parBobPsiF N)).trace.re := fun f b => by
      have h1 := TwoPartyProtocol.bobCheatProb_ofFintype (protocolASRParallel N)
        (QReg N × (Fin N → Bool) × TestSubset N) (parBobInit N) (norm_parBobInit N)
        (parBobU N) (parBobU_mem N) (parBobMeas N) (some f) b
      rw [show parBobStrat N = CheatingBob.ofFintype (protocolASRParallel N)
        (QReg N × (Fin N → Bool) × TestSubset N) (parBobInit N) (norm_parBobInit N)
        (parBobU N) (parBobU_mem N) (parBobMeas N) from rfl, h1]
      change jointProb (asrParallelMeasA N) (parBobMeas N) (parBobPsiF N) (some f) b = _
      simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
      rfl
    have hbranch : ∀ g : Bool,
        (∑ f : UntestedIdx N → Option Bool,
          if (if g then f r₀ = none else f r₀ = some false ∨ f r₀ = some true) then
            ∑ b : UntestedIdx N → Bool, if b r₀ = g then
              (protocolASRParallel N).bobCheatProb (parBobStrat N) (some f) b else 0 else 0) =
        ((parBobPA N r₀ g ⊗ₖ (parMsgOne N ⊗ₖ parBobPB N r₀ g)) *
          pureState (parBobPsiF N)).trace.re := by
      intro g
      simp_rw [hprob_eq]
      have hpull_b : ∀ f : UntestedIdx N → Option Bool,
          (∑ b : UntestedIdx N → Bool, if b r₀ = g then
            (((asrParallelMeasA N).effect (some f) ⊗ₖ
              (parMsgOne N ⊗ₖ (parBobMeas N).effect b)) *
              pureState (parBobPsiF N)).trace.re else 0) =
          (((asrParallelMeasA N).effect (some f) ⊗ₖ
            (parMsgOne N ⊗ₖ parBobPB N r₀ g)) *
            pureState (parBobPsiF N)).trace.re := by
        intro f
        have hite : ∀ b : UntestedIdx N → Bool,
            (if b r₀ = g then
              (((asrParallelMeasA N).effect (some f) ⊗ₖ
                (parMsgOne N ⊗ₖ (parBobMeas N).effect b)) *
                pureState (parBobPsiF N)).trace.re else 0) =
            (((asrParallelMeasA N).effect (some f) ⊗ₖ
              (parMsgOne N ⊗ₖ (if b r₀ = g then (parBobMeas N).effect b else 0))) *
              pureState (parBobPsiF N)).trace.re := fun b => by split_ifs <;> simp
        simp_rw [hite, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sum_kronecker_right]
        rfl
      simp_rw [hpull_b]
      have hite_f : ∀ f : UntestedIdx N → Option Bool,
          (if (if g then f r₀ = none else f r₀ = some false ∨ f r₀ = some true) then
            (((asrParallelMeasA N).effect (some f) ⊗ₖ
              (parMsgOne N ⊗ₖ parBobPB N r₀ g)) *
              pureState (parBobPsiF N)).trace.re else 0) =
          (((if (if g then f r₀ = none else f r₀ = some false ∨ f r₀ = some true) then
              (asrParallelMeasA N).effect (some f) else 0) ⊗ₖ
            (parMsgOne N ⊗ₖ parBobPB N r₀ g)) *
            pureState (parBobPsiF N)).trace.re := fun f => by split_ifs <;> simp
      simp_rw [hite_f, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul, sum_kronecker_left]
      cases g <;> rfl
    have htrue := hbranch true
    simp only [↓reduceIte] at htrue
    rw [parBobEvalG N hN r₀ true] at htrue
    have hfalse := hbranch false
    simp only [Bool.false_eq_true, ↓reduceIte] at hfalse
    rw [parBobEvalG N hN r₀ false] at hfalse
    rw [htrue, hfalse]; norm_num
  have hS : asrParallelBobSuccessProb N hN (parBobStrat N) = 3 / 4 := by
    rw [asrParallelBobSuccessProb_eq]
    simp_rw [hinst]
    have hpos : (Fintype.card (UntestedIdx N) : ℝ) ≠ 0 := by
      rw [Fintype.card_fin]
      exact_mod_cast ne_of_gt ((sub_sqrt_pos_iff N).mpr hN)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  exact hS ▸ asrParallelBobSuccessProb_le_cheatingProb N hN (parBobStrat N)

/-! ### Lemma C.2 and Lemma 1.7 (`main.tex:502-504, 818-829`) for Parallel Protocol 4 -/

/-- Cheating advantage `γ_A` for instance `r` of parallel Protocol 4. -/
@[expose] noncomputable def protocolASRParallelGammaA (N : ℕ) (r : UntestedIdx N) : ℝ :=
  asrParallelAliceCheatingProb N r / (3 / 4)

/-- Average per-instance cheating Bob probability sequence for parallel Protocol 4
(defaulting to `3/4` for `N < 2`). -/
@[expose] noncomputable def protocolASRParallelBobProbSeq (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then asrParallelBobCheatingProb N hN else 3 / 4

/-- Cheating advantage `γ_B(N)` sequence for parallel Protocol 4. -/
@[expose] noncomputable def protocolASRParallelGammaBSeq (N : ℕ) : ℝ :=
  protocolASRParallelBobProbSeq N / (1 / 2)

/-- Overall cheating advantage `γ(N)` sequence for parallel Protocol 4. -/
@[expose] noncomputable def protocolASRParallelGammaSeq (N : ℕ) : ℝ :=
  max ((2 + Real.sqrt 2) / 3) (protocolASRParallelGammaBSeq N)

/-- Lemma C.2 (`main.tex:818-829`) for parallel Protocol 4: the optimal average per-instance
cheating probability of dishonest Bob converges to `3/4` as `N → ∞`. -/
theorem protocolASRParallel_bobCheatingProb_tendsto :
    Tendsto protocolASRParallelBobProbSeq atTop (𝓝 (3 / 4 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min (1 / 16) (min (δ / 12) ((δ / 12) ^ 2))
  have hε0 : 0 < ε := by positivity
  have hε8 : ε < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_term : (3 / 2) * (Real.sqrt ε + ε) ≤ δ / 4 := by
    have h1 : ε ≤ δ / 12 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε ≤ (δ / 12) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq : Real.sqrt ε ≤ δ / 12 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, h2⟩
    linarith
  have hpow1 : Tendsto (fun k : ℕ => 2 * (1 - ε / 2) ^ k) atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - ε / 2) (by linarith) (by linarith)
    simpa using h0.const_mul (2 : ℝ)
  have hpow2 : Tendsto (fun k : ℕ => 2 * (1 - ε ^ 2) ^ k) atTop (𝓝 0) := by
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
    have hε2_lt : ε ^ 2 < 1 := by nlinarith
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - ε ^ 2) (by linarith) (by linarith)
    simpa using h0.const_mul (2 : ℝ)
  rcases (Metric.tendsto_atTop.mp hpow1) (δ / 4) (by linarith) with ⟨K1, hK1⟩
  rcases (Metric.tendsto_atTop.mp hpow2) (δ / 4) (by linarith) with ⟨K2, hK2⟩
  let K3 : ℕ := Nat.ceil (8 / ε) + 4
  let K := max (max K1 K2) K3
  refine ⟨K * K, fun N hN => ?_⟩
  have hK_ge4 : 4 ≤ K := le_trans (by omega : 4 ≤ K3) (le_max_right _ _)
  have hN4 : 4 ≤ N := le_trans (by nlinarith : 4 ≤ K * K) hN
  have hN2 : 2 ≤ N := by omega
  have hk_ge : K ≤ Nat.sqrt N := Nat.le_sqrt.mpr hN
  have hk1 : K1 ≤ Nat.sqrt N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge
  have hk2 : K2 ≤ Nat.sqrt N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge
  have hk3 : K3 ≤ Nat.sqrt N := le_trans (le_max_right _ _) hk_ge
  have hdelta_N : ((Nat.sqrt N : ℝ) + 1) / ((N : ℝ) - (Nat.sqrt N : ℝ) - 1) ≤ ε / 2 := by
    set k := Nat.sqrt N
    have hk_sq : (k : ℝ) * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le N
    have hk_ge_ceil : 8 / ε + 4 ≤ (k : ℝ) := by
      have h1 : (Nat.ceil (8 / ε) : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast hk3
      linarith [Nat.le_ceil (8 / ε)]
    have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by linarith [show (0 : ℝ) < 8 / ε by positivity]
    have hdenom_pos : 0 < (N : ℝ) - (k : ℝ) - 1 := by nlinarith
    rw [div_le_iff₀ hdenom_pos]
    have h8 : 8 ≤ ε * ((k : ℝ) - 4) := by
      have := (div_le_iff₀ hε0).mp (show 8 / ε ≤ (k : ℝ) - 4 by linarith)
      linarith
    nlinarith
  have hub := protocolASRParallel_bobCheatingProb_le_diag ε hε0 hε8 N hN4 hdelta_N
  have hlb := protocolASRParallel_bobCheatingProb_ge N hN2
  have hb1 : 2 * (1 - ε / 2) ^ (Nat.sqrt N) < δ / 4 := by
    have h := hK1 (Nat.sqrt N) hk1
    have hnn : 0 ≤ 2 * (1 - ε / 2) ^ (Nat.sqrt N) :=
      mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  have hb2 : 2 * (1 - ε ^ 2) ^ (Nat.sqrt N) < δ / 4 := by
    have h := hK2 (Nat.sqrt N) hk2
    have hnn : 0 ≤ 2 * (1 - ε ^ 2) ^ (Nat.sqrt N) :=
      mul_nonneg (by norm_num) (pow_nonneg (by nlinarith) _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
    exact h
  simp only [protocolASRParallelBobProbSeq, hN2, ↓reduceDIte, Real.dist_eq]
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Lemma 1.7 (`lemma:ROTFrom12ASR`, `main.tex:502-504`) for parallel Protocol 4:
1. Completeness holds for every `N : ℕ` (with `N - ⌊√N⌋` i.i.d. ROT instances).
2. Dishonest Alice's optimal cheating probability is `cos²(π/8) = (2 + √2)/4` with
   `γ_A = (2 + √2)/3 ∈ (1.138, 1.139)` for every `N : ℕ` and every produced ROT instance `r`.
3. For every `N ≥ 2`, `3/4 ≤ P_B^*(N)`, and as `N → ∞`, `P_B^*(N) → 3/4`, `γ_B(N) → 3/2`,
   and `γ(N) → 3/2`. -/
theorem protocolASRParallel_security :
    (∀ N : ℕ,
      (∀ y : UntestedIdx N → Bool, (protocolASRParallel N).honestProb none y = 0) ∧
      (∀ (g : UntestedIdx N → Option Bool) (y : UntestedIdx N → Bool),
        (protocolASRParallel N).honestProb (some g) y =
          ∏ r : UntestedIdx N, if g r = some (y r) ∨ g r = none then (1 / 4 : ℝ) else 0)) ∧
    (∀ (N : ℕ) (r : UntestedIdx N),
      asrParallelAliceCheatingProb N r = Real.cos (Real.pi / 8) ^ 2 ∧
      protocolASRParallelGammaA N r = (2 + Real.sqrt 2) / 3 ∧
      (1.138 < protocolASRParallelGammaA N r ∧ protocolASRParallelGammaA N r < 1.139)) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N), 3 / 4 ≤ asrParallelBobCheatingProb N hN) ∧
    Tendsto protocolASRParallelBobProbSeq atTop (𝓝 (3 / 4 : ℝ)) ∧
    Tendsto protocolASRParallelGammaBSeq atTop (𝓝 (3 / 2 : ℝ)) ∧
    Tendsto protocolASRParallelGammaSeq atTop (𝓝 (3 / 2 : ℝ)) := by
  have hsqrt_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hComp : ∀ N : ℕ,
      (∀ y : UntestedIdx N → Bool, (protocolASRParallel N).honestProb none y = 0) ∧
      (∀ (g : UntestedIdx N → Option Bool) (y : UntestedIdx N → Bool),
        (protocolASRParallel N).honestProb (some g) y =
          ∏ r : UntestedIdx N, if g r = some (y r) ∨ g r = none then (1 / 4 : ℝ) else 0) :=
    protocolASRParallel_complete
  have hA : ∀ (N : ℕ) (r : UntestedIdx N),
      asrParallelAliceCheatingProb N r = Real.cos (Real.pi / 8) ^ 2 ∧
      protocolASRParallelGammaA N r = (2 + Real.sqrt 2) / 3 ∧
      (1.138 < protocolASRParallelGammaA N r ∧ protocolASRParallelGammaA N r < 1.139) := by
    intro N r
    have h1 := protocolASRParallel_aliceCheatingProb_cos N r
    have h2 : protocolASRParallelGammaA N r = (2 + Real.sqrt 2) / 3 := by
      dsimp only [protocolASRParallelGammaA]
      rw [protocolASRParallel_aliceCheatingProb N r]; ring
    exact ⟨h1, h2, ⟨by linarith, by linarith⟩⟩
  have hBge : ∀ (N : ℕ) (hN : 2 ≤ N), 3 / 4 ≤ asrParallelBobCheatingProb N hN :=
    protocolASRParallel_bobCheatingProb_ge
  have hB := protocolASRParallel_bobCheatingProb_tendsto
  have hGB : Tendsto protocolASRParallelGammaBSeq atTop (𝓝 (3 / 2 : ℝ)) := by
    have heq : protocolASRParallelGammaBSeq = fun N => 2 * protocolASRParallelBobProbSeq N := by
      funext N; dsimp only [protocolASRParallelGammaBSeq]; ring
    rw [heq]
    simpa [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] using hB.const_mul 2
  have hG : Tendsto protocolASRParallelGammaSeq atTop (𝓝 (3 / 2 : ℝ)) := by
    have hev : protocolASRParallelGammaSeq =ᶠ[atTop] protocolASRParallelGammaBSeq := by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      dsimp only [protocolASRParallelGammaSeq]
      have hB' : 3 / 2 ≤ protocolASRParallelGammaBSeq N := by
        dsimp only [protocolASRParallelGammaBSeq, protocolASRParallelBobProbSeq]
        simp only [hN, ↓reduceDIte]
        linarith [hBge N hN]
      have hA_lt : (2 + Real.sqrt 2) / 3 < 3 / 2 := by linarith
      exact max_eq_right (by linarith)
    exact hGB.congr' hev.symm
  exact ⟨hComp, hA, hBge, hB, hGB, hG⟩

end Papers.arxiv_2507_04015
