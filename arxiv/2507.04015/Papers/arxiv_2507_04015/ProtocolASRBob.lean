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

public import Papers.arxiv_2507_04015.ProtocolASRBobUpper

/-!
# Cheating Bob Analysis and Security Summary for Protocol 4 (Lemma C.2 & Lemma 1.7)

Proves Lemma C.2 (`main.tex:818-829`) and Lemma 1.7 (`lemma:ROTFrom12ASR`, `main.tex:502-504`):
for every `N ≥ 2`, `3/4 ≤ rotBobCheatingProb (protocolASR N hN)`, and as `N → ∞`,
`rotBobCheatingProb (protocolASR N hN) → 3/4` against arbitrary entangled, adaptive cheating Bob
strategies, yielding `γ_A = (2 + √2)/3 ∈ (1.138, 1.139)`, `γ_B(N) → 3/2`, and `γ(N) → 3/2`.

## Main results

* `protocolASR_bobCheatingProb_ge`: `3 / 4 ≤ rotBobCheatingProb (protocolASR N hN)` for all `N ≥ 2`.
* `protocolASR_bobCheatingProb_tendsto`: Lemma C.2 (`P_B^*(N) → 3/4` as `N → ∞`).
* `protocolASR_security`: Lemma 1.7 (`lemma:ROTFrom12ASR`, `main.tex:502-504`).
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Lower bound `3 / 4 ≤ P_B^*(N)` for all `N ≥ 2` -/

/-- For every `N ≥ 2`, cheating Bob can achieve success probability at least `3/4` in Protocol 4
by entangling each two-qubit pair with a private qubit in `(1/√2)(|00⟩|0⟩ + |++⟩|1⟩)`, honestly
revealing `|00⟩` or `|++⟩` on all tested sites `S` (passing with probability `1`), announcing
`p_j = 0`, and measuring his private qubit `j` in the `{|+⟩, |-⟩}` basis. -/
theorem protocolASR_bobCheatingProb_ge (N : ℕ) (hN : 2 ≤ N) :
    3 / 4 ≤ rotBobCheatingProb (protocolASR N hN) := by
  let _ : DecidableEq (ASRA N) := Classical.decEq _
  let _ : DecidableEq (ASRMsg N) := Classical.decEq _
  -- Bob's private register `B' = QReg N × (Fin N → Bool) × (TestSubset N × UntestedIdx N)`.
  let B' := QReg N × (Fin N → Bool) × (TestSubset N × UntestedIdx N)
  let _ : DecidableEq B' := Classical.decEq _
  let initB' : EuclideanSpace ℂ B' := WithLp.toLp 2 fun b =>
    if b.2.2 = defaultSR N hN then
      ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
        ∏ i : Fin N, (asrPsi (false, b.2.1 i)).ofLp (b.1 i)
    else 0
  have hnorm_initB' : ‖initB'‖ = 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hinv : ‖((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹‖ ^ 2 = ((2 : ℝ) ^ N)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (le_of_lt h2pos)]
    have hsq : ‖initB'‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type (α₁ := Fin N → Bool)]
      have hsr : ∀ (q : QReg N) (y : Fin N → Bool),
          (∑ sr : TestSubset N × UntestedIdx N, ‖initB'.ofLp (q, y, sr)‖ ^ 2) =
          ((2 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (false, y i))).ofLp q‖ ^ 2 := by
        intro q y
        rw [Finset.sum_eq_single (defaultSR N hN)]
        · simp only [initB', ite_true, norm_mul, mul_pow, hinv, prodKet_apply]
        · intro sr _ hne; simp [initB', hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hsr]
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
    nlinarith [norm_nonneg initB']
  -- Round 0: swap `b.1` into `m.1`.
  let bobEq0 : (ASRMsg N × B') ≃ (ASRMsg N × B') :=
    { toFun := fun ⟨m, b⟩ => ((b.1, m.2), (m.1, b.2))
      invFun := fun ⟨m, b⟩ => ((b.1, m.2), (m.1, b.2))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  -- Round 1: copy `sr = m.2.1` into `b.2.2` and XOR `(false, y_i)` for `i ∈ S` into `m.2.2.1`
  -- (leaving `m.2.2.2 = false`, i.e., `p_j = false`!).
  let bobEq1 : (ASRMsg N × B') ≃ (ASRMsg N × B') :=
    { toFun := fun mb =>
        let sr := mb.1.2.1
        let xS : TestAnn N := fun k => (false, mb.2.2.1 (testedIndex sr.1 k))
        ((mb.1.1, sr, (xorTestAnn mb.1.2.2.1 xS, mb.1.2.2.2)),
          (mb.2.1, mb.2.2.1, Equiv.swap (defaultSR N hN) sr mb.2.2.2))
      invFun := fun mb =>
        let sr := mb.1.2.1
        let xS : TestAnn N := fun k => (false, mb.2.2.1 (testedIndex sr.1 k))
        ((mb.1.1, sr, (xorTestAnn mb.1.2.2.1 xS, mb.1.2.2.2)),
          (mb.2.1, mb.2.2.1, Equiv.swap (defaultSR N hN) sr mb.2.2.2))
      left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => by simp [xorTestAnn_self_cancel]
      right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => by simp [xorTestAnn_self_cancel] }
  let uB' : Fin 3 → Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ := fun r =>
    if r = 0 then permUnitary bobEq0 else if r = 1 then permUnitary bobEq1 else 1
  have huB' : ∀ r, uB' r ∈ unitaryGroup (ASRMsg N × B') ℂ := fun r => by
    by_cases h0 : r = 0
    · simp only [uB', h0, ite_true]; exact permUnitary_mem_unitaryGroup bobEq0
    · by_cases h1 : r = 1
      · subst h1; simp only [uB', show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
        exact permUnitary_mem_unitaryGroup bobEq1
      · simp only [uB', h0, h1, ite_false]; exact one_mem _
  -- Final POVM on `B'`: measure qubit `j = untestedIndex b.2.2.1 b.2.2.2` of `b.2.1` in `{|±⟩}`.
  let yEff (j : Fin N) (g : Bool) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    Matrix.of fun y₁ y₂ =>
      if (∀ i ≠ j, y₁ i = y₂ i) then pureState (pmKet g) (y₁ j) (y₂ j) else 0
  have hyEff_psd : ∀ j g, (yEff j g).PosSemidef := by
    intro j g
    let eY : (Fin N → Bool) ≃ (({ i : Fin N // i ≠ j } → Bool) × Bool) :=
      { toFun := fun y => (fun i => y i.1, y j)
        invFun := fun p i => if h : i = j then p.2 else p.1 ⟨i, h⟩
        left_inv := fun y => by funext i; by_cases h : i = j <;> simp [h]
        right_inv := fun ⟨r, v⟩ => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
    have hsub : yEff j g =
        ((1 : Matrix ({ i : Fin N // i ≠ j } → Bool) ({ i : Fin N // i ≠ j } → Bool) ℂ) ⊗ₖ
          pureState (pmKet g)).submatrix eY eY := by
      ext y₁ y₂
      simp only [yEff, Matrix.of_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply,
        eY, Equiv.coe_fn_mk]
      by_cases h : ∀ i ≠ j, y₁ i = y₂ i
      · have heq : (fun i : { i : Fin N // i ≠ j } => y₁ i.1) = fun i => y₂ i.1 :=
          funext fun i => h i.1 i.2
        simp only [eq_true h, eq_true heq, ↓reduceIte, one_mul]
      · have hne : (fun i : { i : Fin N // i ≠ j } => y₁ i.1) ≠ fun i => y₂ i.1 := fun heq =>
          h fun i hi => congrFun heq ⟨i, hi⟩
        simp only [eq_false h, eq_false hne, ↓reduceIte, zero_mul]
    rw [hsub]
    exact (PosSemidef.one.kronecker (posSemidef_pureState (pmKet g))).submatrix eY
  have hyEff_sum : ∀ j, yEff j false + yEff j true = 1 := by
    intro j
    have hpm : pureState (pmKet false) + pureState (pmKet true) = 1 := by
      have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
      ext b₁ b₂
      simp only [Matrix.add_apply, pureState_apply, pmKet_apply, Matrix.one_apply]
      cases b₁ <;> cases b₂ <;> simp [hst, hmul, hhalf]
    ext y₁ y₂
    simp only [Matrix.add_apply, yEff, Matrix.of_apply, Matrix.one_apply]
    by_cases h : ∀ i ≠ j, y₁ i = y₂ i
    · simp only [eq_true h, ↓reduceIte]
      have h1 := congrFun (congrFun hpm (y₁ j)) (y₂ j)
      simp only [Matrix.add_apply, Matrix.one_apply] at h1
      rw [h1]
      by_cases hj : y₁ j = y₂ j
      · have heq : y₁ = y₂ := funext fun i => if hi : i = j then hi ▸ hj else h i hi
        simp [heq]
      · have hne : y₁ ≠ y₂ := fun heq => hj (congrFun heq j)
        simp [hj, hne]
    · have hne : y₁ ≠ y₂ := fun heq => h fun i _ => congrFun heq i
      simp only [eq_false h, eq_false hne, ↓reduceIte, add_zero]
  let measB' : POVM Bool B' :=
    { effect := fun g => Matrix.of fun b₁ b₂ =>
        if b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 then
          yEff (untestedIndex b₁.2.2.1 b₁.2.2.2) g b₁.2.1 b₂.2.1
        else 0
      posSemidef := fun g => by
        let eB : B' ≃ ((QReg N × (TestSubset N × UntestedIdx N)) × (Fin N → Bool)) :=
          { toFun := fun ⟨q, y, sr⟩ => ((q, sr), y)
            invFun := fun ⟨⟨q, sr⟩, y⟩ => (q, y, sr)
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        have hblk : (Matrix.of fun b₁ b₂ : B' =>
              if b₁.1 = b₂.1 ∧ b₁.2.2 = b₂.2.2 then
                yEff (untestedIndex b₁.2.2.1 b₁.2.2.2) g b₁.2.1 b₂.2.1
              else 0) =
            (∑ c : QReg N × (TestSubset N × UntestedIdx N),
              pureState (basisKet c) ⊗ₖ yEff (untestedIndex c.2.1 c.2.2) g).submatrix eB eB := by
          ext ⟨q₁, y₁, sr₁⟩ ⟨q₂, y₂, sr₂⟩
          simp only [Matrix.of_apply, submatrix_apply, Matrix.sum_apply, kroneckerMap_apply,
            pureState_apply, basisKet_apply, eB]
          by_cases h : q₁ = q₂ ∧ sr₁ = sr₂
          · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]
            symm; rw [Finset.sum_eq_single (q₁, sr₁)]
            · simp
            · intro c _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [h, ite_false]; symm
            refine Finset.sum_eq_zero fun c _ => ?_
            by_cases h1 : (q₁, sr₁) = c
            · subst h1
              have hne : (q₂, sr₂) ≠ (q₁, sr₁) := fun heq =>
                h ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
              simp [hne]
            · simp [h1]
        rw [hblk]
        exact (Matrix.posSemidef_sum Finset.univ fun c _ =>
          (posSemidef_pureState _).kronecker (hyEff_psd _ g)).submatrix eB
      sum_effect := by
        ext ⟨q₁, y₁, sr₁⟩ ⟨q₂, y₂, sr₂⟩
        simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.of_apply, Matrix.one_apply]
        by_cases h : q₁ = q₂ ∧ sr₁ = sr₂
        · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ite_true]
          have h1 := congrFun (congrFun (hyEff_sum (untestedIndex sr₁.1 sr₁.2)) y₁) y₂
          simp only [Matrix.add_apply, Matrix.one_apply] at h1
          rw [add_comm, h1]
          by_cases hy : y₁ = y₂
          · subst hy; simp
          · have hne : (q₁, y₁, sr₁) ≠ (q₁, y₂, sr₁) := fun heq =>
              hy (Prod.mk.inj (Prod.mk.inj heq).2).1
            simp [hy, hne]
        · have hne : (q₁, y₁, sr₁) ≠ (q₂, y₂, sr₂) := fun heq =>
            h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
          simp [h, hne] }
  let S := CheatingBob.ofFintype (protocolASR N hN) B' initB' hnorm_initB' uB' huB' measB'
  -- Evaluate `rotBobSuccessProb (protocolASR N hN) S = 3 / 4`!
  have hS : rotBobSuccessProb (protocolASR N hN) S = 3 / 4 := by
    let uA : Fin 3 → Matrix (ASRA N × ASRMsg N) (ASRA N × ASRMsg N) ℂ :=
      (protocolASR N hN).unitaryA
    set ψf : EuclideanSpace ℂ (ASRA N × (ASRMsg N × B')) :=
      runRounds 3 uA uB'
        (prodState (asrInitA N hN) (prodState (basisKet (defaultASRMsg N hN)) initB'))
    have hψf : ∀ (a : ASRA N) (m : ASRMsg N) (b : B'),
        ψf.ofLp (a, m, b) =
          if a.2.2.1 = (fun k => (false, b.2.1 (testedIndex a.2.1.1 k)), false) ∧
             m = (fun _ => (false, false), a.2.1, (fun _ => (false, false), false)) ∧
             b.1 = (fun _ => (false, false)) ∧ b.2.2 = a.2.1 then
            ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
              ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (prodKet (fun i => asrPsi (false, b.2.1 i))).ofLp a.1
          else 0 := by
      intro ⟨qA, srA, ⟨xSA, pA⟩, cA⟩ ⟨qM, srM, ⟨xSM, pM⟩⟩ ⟨qB, yB, srB⟩
      dsimp only [ψf]
      rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
      have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
      have huA0 : uA 0 = 1 := by
        ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
        simp only [uA, protocolASR_unitaryA, ↓reduceIte, Matrix.one_apply]
      have huA1 : uA 1 = permUnitary (asrAliceEquiv1 N hN) := by
        ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
        simp only [uA, protocolASR_unitaryA, h10, ↓reduceIte]
      have huA2 : uA (Fin.last 2) = permUnitary (asrAliceEquiv2 N) := by
        ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
        simp only [uA, protocolASR_unitaryA, show (Fin.last 2 : Fin 3) ≠ 0 by decide,
          show (Fin.last 2 : Fin 3) ≠ 1 by decide, ↓reduceIte]
      have huB0 : uB' 0 = permUnitary bobEq0 := by simp [uB']
      have huB1 : uB' 1 = permUnitary bobEq1 := by simp [uB', h10]
      have huB2 : uB' (Fin.last 2) = 1 := by simp [uB']
      rw [h11, h00, huA0, huA1, huA2, huB0, huB1, huB2]
      simp only [liftA_one, liftB_one, applyMat_one]
      rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
        applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
      simp only [asrAliceEquiv2_symm_apply, bobEq1, asrAliceEquiv1_symm_apply, bobEq0,
        Equiv.coe_fn_symm_mk, prodState_apply, asrInitA_apply, basisKet_apply, defaultASRMsg_eq,
        initB', prodKet_apply]
      have hx0 : ∀ a b : TestAnn N, xorTestAnn a b = (fun _ => (false, false)) ↔ a = b := by
        intro a b
        constructor
        · intro h; funext k; have hk := congrFun h k
          simp only [xorTestAnn_apply, Prod.mk.injEq] at hk
          exact Prod.ext (by cases h1 : (a k).1 <;> cases h2 : (b k).1 <;> simp_all)
            (by cases h1 : (a k).2 <;> cases h2 : (b k).2 <;> simp_all)
        · intro h; subst h; funext k; simp [xorTestAnn_apply]
      have hsw : ∀ u v : TestSubset N × UntestedIdx N,
          Equiv.swap (defaultSR N hN) u v = defaultSR N hN ↔ v = u := by
        intro u v; constructor
        · intro h; have := congrArg (Equiv.swap (defaultSR N hN) u) h; simpa using this
        · intro h; subst h; simp
      by_cases hc : (xSA, pA) = (fun k => (false, yB (testedIndex srA.1 k)), false) ∧
          (qM, srM, xSM, pM) = (fun _ => (false, false), srA, fun _ => (false, false), false) ∧
          qB = (fun _ => (false, false)) ∧ srB = srA
      · rcases hc with ⟨h1, h2, h3, h4⟩
        rcases Prod.mk.inj h1 with ⟨hx, hp⟩
        rcases Prod.mk.inj h2 with ⟨hqM, h2'⟩
        rcases Prod.mk.inj h2' with ⟨hsrM, h2''⟩
        rcases Prod.mk.inj h2'' with ⟨hxSM, hpM⟩
        subst hx hp hqM hsrM hxSM hpM h3 h4
        rw [(hx0 (fun k => (false, yB (testedIndex srB.1 k))) _).mpr rfl]
        simp only [and_self, ite_true, one_mul, Equiv.swap_apply_right]
        ring
      · simp only [hc, ite_false]
        by_cases hA : qM = (fun _ => (false, false)) ∧
            (xSM, pM) = ((fun _ => (false, false)), false)
        · by_cases hM : qB = (fun _ => (false, false)) ∧
              Equiv.swap (defaultSR N hN) srA srM = defaultSR N hN ∧
              (xorTestAnn xSA (fun k => (false, yB (testedIndex srM.1 k))), pA) =
                (fun _ => (false, false), false)
          · by_cases hB : Equiv.swap (defaultSR N hN) srM srB = defaultSR N hN
            · exfalso
              rcases hA with ⟨hqM, hxm⟩; rcases Prod.mk.inj hxm with ⟨hxSM, hpM⟩
              rcases hM with ⟨hqB, hsr1, hxp⟩; rcases Prod.mk.inj hxp with ⟨hx1, hp1⟩
              have hsrM : srM = srA := (hsw srA srM).mp hsr1
              have hsrB : srB = srM := (hsw srM srB).mp hB
              subst hsrM
              exact hc ⟨Prod.ext ((hx0 _ _).mp hx1) hp1,
                Prod.ext hqM (Prod.ext rfl (Prod.ext hxSM hpM)), hqB, hsrB⟩
            · simp [hB]
          · have hM' : ¬ (qB, Equiv.swap (defaultSR N hN) srA srM,
                xorTestAnn xSA (fun k => (false, yB (testedIndex srM.1 k))), pA) =
                (fun _ => (false, false), defaultSR N hN, fun _ => (false, false), false) := by
              intro heq; rcases Prod.mk.inj heq with ⟨a, b⟩; rcases Prod.mk.inj b with ⟨c, d⟩
              exact hM ⟨a, c, d⟩
            simp [hM']
        · have hA' : ¬ (qM = (fun _ => (false, false)) ∧
              xSM = (fun _ => (false, false)) ∧ pM = false) := fun ⟨hq, hx, hp⟩ =>
            hA ⟨hq, Prod.ext hx hp⟩
          simp [hA']
    -- Single-copy entangled-pair expectation for `|φ⟩ = (1/√2)(|00⟩|0⟩ + |++⟩|1⟩)`:
    -- `(1/2) ∑_{y₁, y₂ : Bool} ⟨Ψ_{0, y₁}, E_g Ψ_{0, y₂}⟩ * ⟨y₁, |±_g⟩⟨±_g| y₂⟩`!
    -- For `g = false` (`E_false = asrSiteEffect false (some false) + (some true)`): equals `1/2`!
    -- For `g = true` (`E_true = asrSiteEffect false none`): equals `1/4`!
    have hsingle : ∀ (g : Bool),
        (2⁻¹ : ℂ) * ∑ y₁ : Bool, ∑ y₂ : Bool,
          (star (asrPsi (false, y₁)).ofLp ⬝ᵥ
            ((if g then asrSiteEffect false none
              else asrSiteEffect false (some false) + asrSiteEffect false (some true)) *ᵥ
              (asrPsi (false, y₂)).ofLp)) *
          pureState (pmKet g) y₁ y₂ =
        if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
      intro g
      have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2⁻¹ : ℂ) := by rw [sq, hmul]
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
    -- Evaluate `rotBobSuccessProb (protocolASR N hN) S` by collapsing the trace cleanly!
    have hcard_pos : (0 : ℝ) < 2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
      have := card_testSubset_prod_pos N hN; positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hcA : ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
        star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹) =
        ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt hcard_pos)]
    have hc2 : ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
        star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt h2pos)]
    let C : ℂ := ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
      (((2 : ℝ) ^ N : ℝ) : ℂ)⁻¹
    have heval_g : ∀ (g : Bool),
        let P_A : Matrix (ASRA N) (ASRA N) ℂ :=
          if g then (protocolASR N hN).measA.effect none
          else (protocolASR N hN).measA.effect (some false) +
            (protocolASR N hN).measA.effect (some true)
        ((P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect g)) *
          pureState ψf).trace =
        if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ) := by
      intro g
      dsimp only
      let eff (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (cA : Bool) :
          Matrix (QReg N) (QReg N) ℂ :=
        if g then asrBranchEffect sr xp cA none
        else asrBranchEffect sr xp cA (some false) + asrBranchEffect sr xp cA (some true)
      let P_A : Matrix (ASRA N) (ASRA N) ℂ :=
        if g then (protocolASR N hN).measA.effect none
        else (protocolASR N hN).measA.effect (some false) +
          (protocolASR N hN).measA.effect (some true)
      have hPA_eq : ∀ a₁ a₂ : ASRA N,
          P_A a₁ a₂ = if a₁.2 = a₂.2 then eff a₁.2.1 a₁.2.2.1 a₁.2.2.2 a₁.1 a₂.1 else 0 := by
        intro a₁ a₂; dsimp only [P_A, eff]
        cases g
        · change (asrMeasA N).effect (some false) a₁ a₂ + (asrMeasA N).effect (some true) a₁ a₂ = _
          rw [asrMeasA_effect_apply, asrMeasA_effect_apply]
          by_cases h : a₁.2 = a₂.2 <;> simp [h]
        · change (asrMeasA N).effect none a₁ a₂ = _
          by_cases h : a₁.2 = a₂.2 <;> simp [asrMeasA_effect_apply, h]
      -- Compute trace directly over `(q₁, sr, cA, y₁)` and `(q₂, y₂)`!
      rw [trace_mul_pureState]
      simp only [dotProduct, mulVec, Pi.star_apply]
      let e : (ASRA N × (ASRMsg N × B')) ≃
          (((TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool) × QReg N) ×
            ((TestAnn N × Bool) × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N))) :=
        { toFun := fun ⟨⟨q₁, sr, xp, cA⟩, m, ⟨qB, y, srB⟩⟩ => ((sr, cA, y, q₁), (xp, m, qB, srB))
          invFun := fun ⟨⟨sr, cA, y, q₁⟩, ⟨xp, m, qB, srB⟩⟩ => ((q₁, sr, xp, cA), m, (qB, y, srB))
          left_inv := fun ⟨⟨_, _, _, _⟩, _, ⟨_, _, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hfix1 : ∀ u : (TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool) × QReg N,
          (∑ v : (TestAnn N × Bool) × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N),
            star (ψf.ofLp (e.symm (u, v))) *
              ∑ z : ASRA N × (ASRMsg N × B'),
                (P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect g))
                  (e.symm (u, v)) z * ψf.ofLp z) =
          C * ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
            if (∀ i ≠ untestedIndex u.1.1 u.1.2, u.2.2.1 i = y₂ i) then
              (star ((prodKet (fun i => asrPsi (false, u.2.2.1 i))).ofLp u.2.2.2) *
                (eff u.1 (fun k => (false, u.2.2.1 (testedIndex u.1.1 k)), false) u.2.1 u.2.2.2 q₂ *
                  (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
                pureState (pmKet g) (u.2.2.1 (untestedIndex u.1.1 u.1.2))
                  (y₂ (untestedIndex u.1.1 u.1.2))
            else 0 := by
        intro ⟨sr, cA, y₁, q₁⟩
        let v₀ : (TestAnn N × Bool) × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N) :=
          ((fun k => (false, y₁ (testedIndex sr.1 k)), false),
           (fun _ => (false, false), sr, (fun _ => (false, false), false)),
           (fun _ => (false, false)), sr)
        rw [Finset.sum_eq_single v₀]
        · simp only [e, Equiv.coe_fn_symm_mk]
          rw [hψf (q₁, sr, v₀.1, cA) v₀.2.1 (v₀.2.2.1, y₁, v₀.2.2.2)]
          have hv₀_ok : v₀.1 = (fun k => (false, y₁ (testedIndex sr.1 k)), false) ∧
              v₀.2.1 = (fun _ => (false, false), sr, (fun _ => (false, false), false)) ∧
              v₀.2.2.1 = (fun _ => (false, false)) ∧ v₀.2.2.2 = sr := ⟨rfl, rfl, rfl, rfl⟩
          simp only [hv₀_ok]
          -- Collapse inner `∑ z` via `e.symm`!
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          have hinnerZ : ∀ u₂ : (TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool) × QReg N,
              (∑ v₂ : (TestAnn N × Bool) × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N),
                (P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect g))
                  ((q₁, sr, v₀.1, cA), v₀.2.1, (v₀.2.2.1, y₁, v₀.2.2.2)) (e.symm (u₂, v₂)) *
                ψf.ofLp (e.symm (u₂, v₂))) =
              if u₂.1 = sr ∧ u₂.2.1 = cA ∧ (∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = u₂.2.2.1 i) then
                ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
                ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                (eff sr v₀.1 cA q₁ u₂.2.2.2 *
                  (prodKet (fun i => asrPsi (false, u₂.2.2.1 i))).ofLp u₂.2.2.2) *
                pureState (pmKet g) (y₁ (untestedIndex sr.1 sr.2))
                  (u₂.2.2.1 (untestedIndex sr.1 sr.2))
              else 0 := by
            intro ⟨sr₂, cA₂, y₂, q₂⟩
            by_cases hu : sr₂ = sr ∧ cA₂ = cA ∧ (∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = y₂ i)
            · rcases hu with ⟨hsr2, hcA2, hy_eq⟩
              subst sr₂ cA₂
              have hu_eq : sr = sr ∧ cA = cA ∧ (∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = y₂ i) :=
                ⟨rfl, rfl, hy_eq⟩
              rw [ite_eq_left_of_eq_true _ _ (eq_true hu_eq)]
              -- Since `y₁, y₂` agree on all `i ≠ j`, they agree on `S`, so `v₂` MUST equal `v₀`.
              have hxS_eq : (fun k => (false, y₂ (testedIndex sr.1 k))) =
                  (fun k => (false, y₁ (testedIndex sr.1 k))) := by
                funext k; congr 1
                exact (hy_eq (testedIndex sr.1 k) (testedIndex_ne_untestedIndex sr.1 k sr.2)).symm
              rw [Finset.sum_eq_single v₀]
              · simp only [e, Equiv.coe_fn_symm_mk, kroneckerMap_apply, hPA_eq, Matrix.one_apply,
                  measB', Matrix.of_apply, yEff]
                rw [hψf (q₂, sr, v₀.1, cA) v₀.2.1 (v₀.2.2.1, y₂, v₀.2.2.2)]
                dsimp only [v₀]
                rw [hxS_eq, ite_eq_left_of_eq_true _ _ (eq_true hy_eq)]
                simp only [and_self, ↓reduceIte, one_mul]
                ring
              · intro ⟨w1, w2, w3, w4⟩ _ hne
                simp only [e, Equiv.coe_fn_symm_mk, kroneckerMap_apply, hPA_eq, Matrix.one_apply,
                  measB', Matrix.of_apply]
                have hnot : ¬ (w1 = v₀.1 ∧ w2 = v₀.2.1 ∧ w3 = v₀.2.2.1 ∧ w4 = v₀.2.2.2) := by
                  rintro ⟨a, b, c, d⟩; exact hne (Prod.ext a (Prod.ext b (Prod.ext c d)))
                by_cases h1 : w1 = v₀.1
                · by_cases h2 : w2 = v₀.2.1
                  · by_cases h3 : w3 = v₀.2.2.1
                    · have h4 : v₀.2.2.2 ≠ w4 := fun h4 => hnot ⟨h1, h2, h3, h4.symm⟩
                      simp [h4]
                    · have h3' : v₀.2.2.1 ≠ w3 := Ne.symm h3; simp [h3']
                  · have h2' : v₀.2.1 ≠ w2 := Ne.symm h2; simp [h2']
                · have h1' : (sr, v₀.1, cA) ≠ (sr, w1, cA) := fun heq =>
                    h1 (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
                  simp [h1']
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp only [eq_false hu, ↓reduceIte]
              refine Finset.sum_eq_zero fun ⟨w1, w2, w3, w4⟩ _ => ?_
              simp only [e, Equiv.coe_fn_symm_mk, kroneckerMap_apply, hPA_eq, Matrix.one_apply,
                measB', Matrix.of_apply, yEff]
              by_cases hsr : sr = sr₂
              · subst hsr
                by_cases hc : cA = cA₂
                · subst hc
                  have hny : ¬ ∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = y₂ i :=
                    fun hy => hu ⟨rfl, rfl, hy⟩
                  simp [v₀, eq_false hny]
                · have hne : (sr, v₀.1, cA) ≠ (sr, w1, cA₂) := fun heq =>
                    hc (Prod.mk.inj (Prod.mk.inj heq).2).2
                  simp [hne]
              · have hne : (sr, v₀.1, cA) ≠ (sr₂, w1, cA₂) := fun heq => hsr (Prod.mk.inj heq).1
                simp [hne]
          trans (star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                ℝ) : ℂ)⁻¹ *
                ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                (prodKet fun i => asrPsi (false, y₁ i)).ofLp q₁) *
              ∑ u₂ : (TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool) × QReg N,
                if u₂.1 = sr ∧ u₂.2.1 = cA ∧ (∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = u₂.2.2.1 i) then
                  ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
                  ((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                  (eff sr v₀.1 cA q₁ u₂.2.2.2 *
                    (prodKet (fun i => asrPsi (false, u₂.2.2.1 i))).ofLp u₂.2.2.2) *
                  pureState (pmKet g) (y₁ (untestedIndex sr.1 sr.2))
                    (u₂.2.2.1 (untestedIndex sr.1 sr.2))
                else 0)
          · congr 1; exact Finset.sum_congr rfl fun u₂ _ => hinnerZ u₂
          rw [Fintype.sum_prod_type (α₁ := TestSubset N × UntestedIdx N)]
          rw [Finset.sum_eq_single sr]
          · simp only [true_and]
            rw [Fintype.sum_prod_type (α₁ := Bool)]
            rw [Finset.sum_eq_single cA]
            · simp only [true_and]
              rw [Fintype.sum_prod_type (α₁ := Fin N → Bool), Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y₂ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              by_cases hy : ∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = y₂ i
              · simp only [eq_true hy, ↓reduceIte, star_mul]
                dsimp only [C, v₀]
                calc star ((prodKet fun i => asrPsi (false, y₁ i)).ofLp q₁) *
                      (star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                        star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                          ℝ) : ℂ)⁻¹)) *
                      ((((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                          ℝ) : ℂ)⁻¹) *
                        (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                        (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA q₁ q₂ *
                          (prodKet fun i => asrPsi (false, y₂ i)).ofLp q₂) *
                        pureState (pmKet g) (y₁ (untestedIndex sr.1 sr.2))
                          (y₂ (untestedIndex sr.1 sr.2)))
                    = ((((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                          ℝ) : ℂ)⁻¹) *
                        star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                          ℝ) : ℂ)⁻¹)) *
                      ((((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                        star (((Real.sqrt ((2 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)) *
                      ((star ((prodKet fun i => asrPsi (false, y₁ i)).ofLp q₁) *
                        (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA q₁ q₂ *
                          (prodKet fun i => asrPsi (false, y₂ i)).ofLp q₂)) *
                        pureState (pmKet g) (y₁ (untestedIndex sr.1 sr.2))
                          (y₂ (untestedIndex sr.1 sr.2))) := by ring
                  _ = _ := by rw [hcA, hc2, mul_assoc]
              · simp only [eq_false hy, ↓reduceIte, mul_zero]
            · intro c₂ _ hne
              refine Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro sr₂ _ hne
            refine Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ⟨w1, w2, w3, w4⟩ _ hne
          simp only [e, Equiv.coe_fn_symm_mk]
          rw [hψf (q₁, sr, w1, cA) w2 (w3, y₁, w4)]
          have hnot : ¬ (w1 = v₀.1 ∧ w2 = v₀.2.1 ∧ w3 = v₀.2.2.1 ∧ w4 = v₀.2.2.2) := by
            rintro ⟨a, b, c, d⟩; exact hne (Prod.ext a (Prod.ext b (Prod.ext c d)))
          simp [hnot, v₀]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      trans (∑ u : (TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool) × QReg N,
          C * ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
            if (∀ i ≠ untestedIndex u.1.1 u.1.2, u.2.2.1 i = y₂ i) then
              (star ((prodKet (fun i => asrPsi (false, u.2.2.1 i))).ofLp u.2.2.2) *
                (eff u.1 (fun k => (false, u.2.2.1 (testedIndex u.1.1 k)), false) u.2.1 u.2.2.2 q₂ *
                  (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
                pureState (pmKet g) (u.2.2.1 (untestedIndex u.1.1 u.1.2))
                  (y₂ (untestedIndex u.1.1 u.1.2))
            else 0)
      · exact Finset.sum_congr rfl fun u _ => hfix1 u
      rw [← Finset.mul_sum, Fintype.sum_prod_type (α₁ := TestSubset N × UntestedIdx N)]
      simp_rw [Fintype.sum_prod_type (α₁ := Bool), Fintype.sum_prod_type (α₁ := Fin N → Bool)]
      -- For each `(sr, cA)`, sum over `(y₁, y₂)` (agreeing off `j`) and `(q₁, q₂)`!
      -- Every site `i ∈ S` passes the test with prob 1 (`⟨Ψ_{0, y_i}, |Ψ⟩⟨Ψ| Ψ⟩ = 1`),
      -- so abort term vanishes, and every site `i ∉ S ∪ {j}` has `⟨Ψ_{0, y_i}, Ψ_{0, y_i}⟩ = 1`!
      have hsr_val : ∀ (sr : TestSubset N × UntestedIdx N) (cA : Bool),
          (∑ y₁ : Fin N → Bool, ∑ q₁ : QReg N, ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
            if (∀ i ≠ untestedIndex sr.1 sr.2, y₁ i = y₂ i) then
              (star ((prodKet (fun i => asrPsi (false, y₁ i))).ofLp q₁) *
                (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA q₁ q₂ *
                  (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
                pureState (pmKet g) (y₁ (untestedIndex sr.1 sr.2))
                  (y₂ (untestedIndex sr.1 sr.2))
            else 0) =
          (((2 : ℝ) ^ N : ℝ) : ℂ) * (if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ)) := by
        intro sr cA
        let j := untestedIndex sr.1 sr.2
        have hswap : ∀ y₁ : Fin N → Bool,
            (∑ q₁ : QReg N, ∑ y₂ : Fin N → Bool, ∑ q₂ : QReg N,
              if (∀ i ≠ j, y₁ i = y₂ i) then
                (star ((prodKet (fun i => asrPsi (false, y₁ i))).ofLp q₁) *
                  (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA q₁ q₂ *
                    (prodKet (fun i => asrPsi (false, y₂ i))).ofLp q₂)) *
                  pureState (pmKet g) (y₁ j) (y₂ j)
              else 0) =
            ∑ y₂ : Fin N → Bool,
              if (∀ i ≠ j, y₁ i = y₂ i) then
                (star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
                  (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA *ᵥ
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
                (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA *ᵥ
                  (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
                pureState (pmKet g) (y₁ j) (y₂ j)
            else 0)
        · exact Finset.sum_congr rfl fun y₁ _ => hswap y₁
        -- Matrix element `⟨⊗ Ψ_{0, y₁}, eff * ⊗ Ψ_{0, y₂}⟩` when `y₁, y₂` agree off `j`.
        have hme : ∀ (y₁ y₂ : Fin N → Bool), (∀ i ≠ j, y₁ i = y₂ i) →
            star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
              (eff sr (fun k => (false, y₁ (testedIndex sr.1 k)), false) cA *ᵥ
                (prodKet (fun i => asrPsi (false, y₂ i))).ofLp) =
            star (asrPsi (false, y₁ j)).ofLp ⬝ᵥ
              ((if g then asrSiteEffect false none
                else asrSiteEffect false (some false) + asrSiteEffect false (some true)) *ᵥ
                (asrPsi (false, y₂ j)).ofLp) := by
          intro y₁ y₂ hy
          let xp : TestAnn N × Bool := (fun k => (false, y₁ (testedIndex sr.1 k)), false)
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
          have hself : ∀ (i : Fin N) (h : i ∈ sr.1.1),
              star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
                (pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩))) *ᵥ
                  (asrPsi (false, y₂ i)).ofLp) = 1 := by
            intro i h
            have hne : i ≠ j := fun heq =>
              untestedIndex_notMem sr.1 sr.2 (by dsimp only [j] at heq; rwa [← heq])
            rw [← hy i hne]
            have hidx : testedIndex sr.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩) = i :=
              congrArg Subtype.val ((sr.1.1.orderIsoOfFin sr.1.2).apply_symm_apply ⟨i, h⟩)
            have hxeq : xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩) = (false, y₁ i) := by
              dsimp only [xp]; rw [hidx]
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
          have habort0 : star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
              (((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1) *ᵥ
                (prodKet (fun i => asrPsi (false, y₂ i))).ofLp) = 0 := by
            rw [sub_mulVec, dotProduct_sub, ← tensorMat_one N, asrTestPassProj_eq, hfac, hfac]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [untestedIndex_notMem sr.1 sr.2, ↓reduceDIte, j]
            have h1 : ∏ i ∈ Finset.univ.erase j,
                star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
                  ((1 : Matrix QubitPair QubitPair ℂ) *ᵥ (asrPsi (false, y₂ i)).ofLp) = 1 :=
              Finset.prod_eq_one fun i hi => by
                rw [← hy i (Finset.ne_of_mem_erase hi)]; exact hnorm1 i
            have h2 : ∏ i ∈ Finset.univ.erase j,
                star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
                  ((if h : i ∈ sr.1.1 then
                      pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
                    else 1) *ᵥ (asrPsi (false, y₂ i)).ofLp) = 1 :=
              Finset.prod_eq_one fun i hi => by
                by_cases hS : i ∈ sr.1.1
                · simp only [hS, ↓reduceDIte]; exact hself i hS
                · simp only [hS, ↓reduceDIte]; rw [← hy i (Finset.ne_of_mem_erase hi)]
                  exact hnorm1 i
            rw [h1, h2, sub_self]
          have hpass : ∀ E : Matrix QubitPair QubitPair ℂ,
              star (prodKet (fun i => asrPsi (false, y₁ i))).ofLp ⬝ᵥ
                (asrPassAndSite sr.1 sr.2 xp.1 E *ᵥ
                  (prodKet (fun i => asrPsi (false, y₂ i))).ofLp) =
              star (asrPsi (false, y₁ j)).ofLp ⬝ᵥ (E *ᵥ (asrPsi (false, y₂ j)).ofLp) := by
            intro E
            rw [asrPassAndSite_eq, hfac, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            simp only [untestedIndex_notMem sr.1 sr.2, ↓reduceDIte, ite_true, j]
            have hrest : ∏ i ∈ Finset.univ.erase j,
                star (asrPsi (false, y₁ i)).ofLp ⬝ᵥ
                  ((if h : i ∈ sr.1.1 then
                      pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
                    else if i = j then E else 1) *ᵥ (asrPsi (false, y₂ i)).ofLp) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have hne : i ≠ j := Finset.ne_of_mem_erase hi
                by_cases hS : i ∈ sr.1.1
                · simp only [hS, ↓reduceDIte]; exact hself i hS
                · simp only [hS, hne, ↓reduceDIte, ite_false]; rw [← hy i hne]; exact hnorm1 i
            rw [hrest, mul_one]
          dsimp only [xp] at habort0 hpass
          dsimp only [eff]
          cases g
          · simp only [Bool.false_eq_true, ↓reduceIte, asrBranchEffect_eq]
            cases cA
            · simp [add_mulVec, dotProduct_add, hpass, habort0]
            · simp [add_mulVec, dotProduct_add, hpass]
          · simp only [↓reduceIte, asrBranchEffect_eq]
            cases cA
            · simp [hpass]
            · simp [add_mulVec, dotProduct_add, hpass, habort0]
        -- Reindex `(y₁, y₂)` via `yRest : {i // i ≠ j} → Bool` and `(b₁, b₂ : Bool)`!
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
                  (eff sr (fun k => (false, eY.symm (yRest, b₁) (testedIndex sr.1 k)), false) cA *ᵥ
                    (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
                  pureState (pmKet g) (eY.symm (yRest, b₁) j) (y₂ j)
              else 0) =
            (2 : ℂ) * (if g then (4⁻¹ : ℂ) else (2⁻¹ : ℂ)) := by
          intro yRest
          have h1 : ∀ b₁ : Bool,
              (∑ y₂ : Fin N → Bool,
                if (∀ i ≠ j, eY.symm (yRest, b₁) i = y₂ i) then
                  (star (prodKet (fun i => asrPsi (false, eY.symm (yRest, b₁) i))).ofLp ⬝ᵥ
                    (eff sr (fun k => (false, eY.symm (yRest, b₁) (testedIndex sr.1 k)), false)
                        cA *ᵥ
                      (prodKet (fun i => asrPsi (false, y₂ i))).ofLp)) *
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
          have hs := hsingle g
          linear_combination 2 * hs
        simp_rw [hinnerY]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h2N : (2 : ℂ) ^ N = (2 : ℂ) ^ (N - 1) * 2 := by
          have hN1 : N = (N - 1) + 1 := by omega
          conv_lhs => rw [hN1, pow_succ]
        rw [h2N]; ring
      simp_rw [hsr_val]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
      dsimp only [C]
      have hcard_ne : (Fintype.card (TestSubset N × UntestedIdx N) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (card_testSubset_prod_pos N hN)
      have h2N_ne : ((2 : ℂ) ^ N) ≠ 0 := by positivity
      cases g <;> (push_cast; field_simp [hcard_ne, h2N_ne])
    rw [rotBobSuccessProb_eq, Fintype.sum_option, Fintype.sum_bool]
    simp only [assertBit_some, assertBit_none]
    have hnone : (protocolASR N hN).bobCheatProb S none true =
        (((asrMeasA N).effect none ⊗ₖ
          ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect true)) *
            pureState ψf).trace.re := by
      have h1 := TwoPartyProtocol.bobCheatProb_ofFintype (protocolASR N hN) B' initB' hnorm_initB'
        uB' huB' measB' none true
      rw [show S = CheatingBob.ofFintype (protocolASR N hN) B' initB' hnorm_initB' uB' huB' measB'
        from rfl, h1, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
      rfl
    have hsome : (protocolASR N hN).bobCheatProb S (some true) false +
        (protocolASR N hN).bobCheatProb S (some false) false =
        ((((asrMeasA N).effect (some false) + (asrMeasA N).effect (some true)) ⊗ₖ
          ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect false)) *
            pureState ψf).trace.re := by
      have h1 := TwoPartyProtocol.bobCheatProb_ofFintype (protocolASR N hN) B' initB' hnorm_initB'
        uB' huB' measB' (some true) false
      have h2 := TwoPartyProtocol.bobCheatProb_ofFintype (protocolASR N hN) B' initB' hnorm_initB'
        uB' huB' measB' (some false) false
      rw [show S = CheatingBob.ofFintype (protocolASR N hN) B' initB' hnorm_initB' uB' huB' measB'
        from rfl, h1, h2, jointProb_eq_densityProb, jointProb_eq_densityProb, POVM.densityProb,
        POVM.densityProb, jointPOVM_effect, jointPOVM_effect]
      rw [add_comm, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker]; rfl
    rw [hnone, hsome]
    have ht := heval_g true
    have hf := heval_g false
    simp only [Bool.false_eq_true, ↓reduceIte] at ht hf
    change (((asrMeasA N).effect none ⊗ₖ
      ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect true)) * pureState ψf).trace =
      (4⁻¹ : ℂ) at ht
    change ((((asrMeasA N).effect (some false) + (asrMeasA N).effect (some true)) ⊗ₖ
      ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB'.effect false)) * pureState ψf).trace =
      (2⁻¹ : ℂ) at hf
    rw [ht, hf]
    norm_num
  exact hS ▸ rotBobSuccessProb_le_cheatingProb (protocolASR N hN) S

/-! ### Lemma C.2 and Lemma 1.7 (`main.tex:502-504, 818-829`) -/

/-- Cheating Bob probability sequence for Protocol 4 (defaulting to `3/4` for `N < 2`). -/
@[expose] noncomputable def protocolASRBobProbSeq (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then rotBobCheatingProb (protocolASR N hN) else 3 / 4

/-- Cheating advantage `γ_B(N)` sequence for Protocol 4. -/
@[expose] noncomputable def protocolASRGammaBSeq (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then rotGammaB (protocolASR N hN) else 3 / 2

/-- Overall cheating advantage `γ(N)` sequence for Protocol 4. -/
@[expose] noncomputable def protocolASRGammaSeq (N : ℕ) : ℝ :=
  if hN : 2 ≤ N then rotGamma (protocolASR N hN) else 3 / 2

/-- Lemma C.2 (`main.tex:818-829`): the optimal cheating probability of dishonest Bob in
Protocol 4 converges to `3/4` as `N → ∞`. -/
theorem protocolASR_bobCheatingProb_tendsto :
    Tendsto protocolASRBobProbSeq atTop (𝓝 (3 / 4 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose `ε ∈ (0, 1/8)` so small that `(3/2)*(√ε + ε) < δ / 2`.
  let ε : ℝ := min (1 / 16) (min (δ / 12) ((δ / 12) ^ 2))
  have hε0 : 0 < ε := by positivity
  have hε8 : ε < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_term : (3 / 2) * (Real.sqrt ε + ε) ≤ δ / 4 := by
    have h1 : ε ≤ δ / 12 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε ≤ (δ / 12) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsq : Real.sqrt ε ≤ δ / 12 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, h2⟩
    linarith
  -- Choose `N₀ ≥ 4` large enough that:
  -- (a) `(√N + 1) / (N - √N - 1) ≤ ε / 2`,
  -- (b) `2 * (1 - ε / 2)^(√N) ≤ δ / 4`, and
  -- (c) `2 * (1 - ε^2)^(√N) ≤ δ / 4`.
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
  have hub := protocolASR_bobCheatingProb_le_diag ε hε0 hε8 N hN4 hdelta_N
  have hlb := protocolASR_bobCheatingProb_ge N hN2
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
  simp only [protocolASRBobProbSeq, hN2, ↓reduceDIte, Real.dist_eq]
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Lemma 1.7 (`lemma:ROTFrom12ASR`, `main.tex:502-504`): complete security summary for Protocol 4:
`P_A^* = cos²(π/8) = (2 + √2)/4` and `γ_A = (2 + √2)/3 ∈ (1.138, 1.139)` for all `N ≥ 2`, while
`P_B^*(N) → 3/4`, `γ_B(N) → 3/2`, and `γ(N) → 3/2` as `N → ∞`. -/
theorem protocolASR_security :
    (∀ (N : ℕ) (hN : 2 ≤ N),
      rotAliceCheatingProb (protocolASR N hN) = Real.cos (Real.pi / 8) ^ 2 ∧
      rotGammaA (protocolASR N hN) = (2 + Real.sqrt 2) / 3 ∧
      (1.138 < rotGammaA (protocolASR N hN) ∧ rotGammaA (protocolASR N hN) < 1.139)) ∧
    Tendsto protocolASRBobProbSeq atTop (𝓝 (3 / 4 : ℝ)) ∧
    Tendsto protocolASRGammaBSeq atTop (𝓝 (3 / 2 : ℝ)) ∧
    Tendsto protocolASRGammaSeq atTop (𝓝 (3 / 2 : ℝ)) := by
  have hsqrt_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hA : ∀ (N : ℕ) (hN : 2 ≤ N),
      rotAliceCheatingProb (protocolASR N hN) = Real.cos (Real.pi / 8) ^ 2 ∧
      rotGammaA (protocolASR N hN) = (2 + Real.sqrt 2) / 3 ∧
      (1.138 < rotGammaA (protocolASR N hN) ∧ rotGammaA (protocolASR N hN) < 1.139) := by
    intro N hN
    have h1 := protocolASR_aliceCheatingProb_cos N hN
    have h2 : rotGammaA (protocolASR N hN) = (2 + Real.sqrt 2) / 3 := by
      rw [rotGammaA_eq, protocolASR_aliceCheatingProb N hN]; ring
    exact ⟨h1, h2, ⟨by linarith, by linarith⟩⟩
  have hB := protocolASR_bobCheatingProb_tendsto
  have hGB : Tendsto protocolASRGammaBSeq atTop (𝓝 (3 / 2 : ℝ)) := by
    have heq : protocolASRGammaBSeq = fun N => 2 * protocolASRBobProbSeq N := by
      funext N; dsimp only [protocolASRGammaBSeq, protocolASRBobProbSeq]
      split_ifs with hN
      · rw [rotGammaB_eq]; ring
      · norm_num
    rw [heq]
    simpa [show (2 : ℝ) * (3 / 4) = 3 / 2 by norm_num] using hB.const_mul 2
  have hG : Tendsto protocolASRGammaSeq atTop (𝓝 (3 / 2 : ℝ)) := by
    have hev : protocolASRGammaSeq =ᶠ[atTop] protocolASRGammaBSeq := by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      simp only [protocolASRGammaSeq, protocolASRGammaBSeq, hN, ↓reduceDIte, rotGamma_eq]
      have hA' := (hA N hN).2.2.2
      have hB' : 3 / 2 ≤ rotGammaB (protocolASR N hN) := by
        rw [rotGammaB_eq]; linarith [protocolASR_bobCheatingProb_ge N hN]
      exact max_eq_right (by linarith)
    exact hGB.congr' hev.symm
  exact ⟨hA, hB, hGB, hG⟩

end Papers.arxiv_2507_04015
