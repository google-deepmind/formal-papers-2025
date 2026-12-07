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


public import Papers.arxiv_2507_04015.ProtocolCKSAlice

/-!
# Protocol 3: Cheating Bob Security Analysis and Lemma 1.5 (Section 1.3 & Appendix B)

Proves Lemma B.2 (`main.tex:780-787`) and Lemma 1.5 (`main.tex:441-443`) from Andersson, Bansal,
Peat, Sikora, and Wu, *"Quantum protocols for Rabin oblivious transfer"* (`arXiv:2507.04015`):

* `protocolReductionFromCKS_bobCheatingProb` (Lemma B.2): `P_B^* = 3/4`.
* `protocolReductionFromCKS_security` (Lemma 1.5): `P_A^* = cos²(π/8)`, `P_B^* = 3/4`,
  `γ_A = (2 + √2)/3` (`1.138 < γ_A < 1.139`), `γ_B = 3/2`, and `γ = 3/2`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-- Lemma B.2 (`main.tex:780-787`): Dishonest Bob's optimal cheating probability in Protocol 3
is `P_B^* = 3/4`. -/
theorem protocolReductionFromCKS_bobCheatingProb :
    rotBobCheatingProb protocolReductionFromCKS = 3 / 4 := by
  apply le_antisymm
  · refine rotBobCheatingProb_le fun S => ?_
    -- After Round 0 (`U_A 0` then `S.unitaryB 0`), Alice holds `(a, q₁)` and `q₂ = 0`, `pA =
    -- false`,
    -- while `M × B'` is in `applyMat (S.unitaryB 0) (prodState |q, false⟩ S.initB)` for `q = q₁`!
    -- Define the unit vector `ψ_q` on `M × B'` produced when Alice sends `|q⟩` in Round 0.
    let ψ : Fin 3 → EuclideanSpace ℂ ((Fin 3 × Bool) × Fin (S.ancDim + 1)) := fun q =>
      applyMat (S.unitaryB 0) (prodState (basisKet (q, false)) S.initB)
    have hnormψ : ∀ q : Fin 3, ‖ψ q‖ = 1 := fun q => by
      rw [norm_applyMat (S.unitaryB_mem 0), norm_prodState, norm_basisKet, S.initB_norm, mul_one]
    -- After Round 1 (`U_A 1` swaps `(q₂, pA)` with `(mQ, mP)`, then `S.unitaryB 1` acts on
    -- `(mQ, mP) × B'` where `(mQ, mP) = (0, false)`!), Bob's POVM `S.measB` measures `B'`.
    -- Thus for each `(pA, g) : Bool × Bool`, Bob's effective POVM element on `B'` (after
    -- `S.unitaryB 1` applied to `|(0, false)⟩ ⊗ ·`) is `F_g : Matrix B' B' ℂ`:
    -- specifically `⟨b₁, F g b₂⟩ = ⟨((0,false), b₁), U_{B,1}ᴴ (I_M ⊗ S.measB.effect g) U_{B,1}
    -- ((0,false), b₂)⟩`.
    let U1 : Matrix ((Fin 3 × Bool) × Fin (S.ancDim + 1))
        ((Fin 3 × Bool) × Fin (S.ancDim + 1)) ℂ := S.unitaryB 1
    let E1 : Bool → Matrix ((Fin 3 × Bool) × Fin (S.ancDim + 1))
        ((Fin 3 × Bool) × Fin (S.ancDim + 1)) ℂ := fun g =>
      U1ᴴ * ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ S.measB.effect g) * U1
    let F : Bool → Matrix (Fin (S.ancDim + 1)) (Fin (S.ancDim + 1)) ℂ := fun g =>
      Matrix.of fun b₁ b₂ => E1 g ((0, false), b₁) ((0, false), b₂)
    have hE1_psd : ∀ g : Bool, (E1 g).PosSemidef := fun g =>
      (PosSemidef.one.kronecker (S.measB.posSemidef g)).conjTranspose_mul_mul_same U1
    have hF_psd : ∀ g : Bool, (F g).PosSemidef := fun g =>
      (hE1_psd g).submatrix (fun b => ((0, false), b))
    have hF_sum : F false + F true = 1 := by
      have hE1_sum : E1 false + E1 true = 1 := by
        dsimp only [E1]
        rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.kronecker_add]
        have hs := S.measB.sum_effect
        rw [Fintype.sum_bool] at hs
        rw [add_comm (S.measB.effect false), hs, one_kronecker_one, Matrix.mul_one]
        exact mem_unitaryGroup_iff'.mp (S.unitaryB_mem 1)
      ext b₁ b₂
      simp only [Matrix.add_apply, F, of_apply, Matrix.one_apply]
      have h := congrFun (congrFun hE1_sum ((0, false), b₁)) ((0, false), b₂)
      simpa only [Matrix.add_apply, Matrix.one_apply, Prod.mk.injEq, true_and] using h
    -- Express the final state of `bobCheatState S` right before `S.unitaryB 1`:
    let ψMid : EuclideanSpace ℂ
        (((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin (S.ancDim + 1))) :=
      applyMat (liftA (permUnitary cksAliceRecvEquiv))
        (applyMat (liftB (S.unitaryB 0))
          (applyMat (liftA (permUnitary cksAliceSendEquiv))
            (prodState cksInitA (prodState (basisKet ((0 : Fin 3), false)) S.initB))))
    have hψMid : ∀ (a : Bool) (q₁ q₂ : Fin 3) (pA : Bool) (mQ : Fin 3) (mP : Bool)
        (b' : Fin (S.ancDim + 1)),
        ψMid.ofLp (((a, q₁), (q₂, pA)), (mQ, mP), b') =
        if mQ = 0 ∧ mP = false ∧ (q₁ = boolToQutrit a ∨ q₁ = 2) then
          (2⁻¹ : ℂ) * (ψ q₁).ofLp ((q₂, pA), b')
        else 0 := by
      intro a q₁ q₂ pA mQ mP b'
      dsimp only [ψMid]
      rw [applyMat_liftA_permUnitary_apply]
      simp only [cksAliceRecvEquiv_symm_apply]
      simp only [applyMat_apply, mulVec, dotProduct, liftB_apply]
      rw [Fintype.sum_prod_type]
      have hcoll : ∀ x : (Bool × Fin 3) × (Fin 3 × Bool),
          (∑ y : (Fin 3 × Bool) × Fin (S.ancDim + 1),
            (if ((a, q₁), (mQ, mP)) = x then S.unitaryB 0 ((q₂, pA), b') y else 0) *
            (applyMat (liftA (permUnitary cksAliceSendEquiv))
              (prodState cksInitA (prodState (basisKet ((0 : Fin 3), false)) S.initB))).ofLp
              (x, y)) =
          if x = ((a, q₁), (mQ, mP)) then
            ∑ y : (Fin 3 × Bool) × Fin (S.ancDim + 1),
              S.unitaryB 0 ((q₂, pA), b') y *
              (applyMat (liftA (permUnitary cksAliceSendEquiv))
                (prodState cksInitA (prodState (basisKet ((0 : Fin 3), false)) S.initB))).ofLp
                (((a, q₁), (mQ, mP)), y)
          else 0 := by
        intro x
        by_cases hx : x = ((a, q₁), (mQ, mP))
        · subst hx; simp
        · simp only [hx, ite_false]
          refine Finset.sum_eq_zero fun y _ => by simp only [Ne.symm hx, ite_false, zero_mul]
      trans (∑ x : (Bool × Fin 3) × (Fin 3 × Bool),
        if x = ((a, q₁), (mQ, mP)) then
          ∑ y : (Fin 3 × Bool) × Fin (S.ancDim + 1),
            S.unitaryB 0 ((q₂, pA), b') y *
            (applyMat (liftA (permUnitary cksAliceSendEquiv))
              (prodState cksInitA (prodState (basisKet ((0 : Fin 3), false)) S.initB))).ofLp
              (((a, q₁), (mQ, mP)), y)
        else 0)
      · exact Finset.sum_congr rfl fun x _ => hcoll x
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      have hsend : ∀ y : (Fin 3 × Bool) × Fin (S.ancDim + 1),
          (applyMat (liftA (permUnitary cksAliceSendEquiv))
            (prodState cksInitA (prodState (basisKet ((0 : Fin 3), false)) S.initB))).ofLp
            (((a, q₁), (mQ, mP)), y) =
          if mQ = 0 ∧ mP = false ∧ (q₁ = boolToQutrit a ∨ q₁ = 2) then
            (2⁻¹ : ℂ) * ((basisKet (q₁, false)).ofLp y.1 * S.initB.ofLp y.2)
          else 0 := by
        rintro ⟨⟨kQ, kP⟩, b₂⟩
        rw [applyMat_liftA_permUnitary_apply]
        simp only [cksAliceSendEquiv_symm_apply,
          prodState_apply, cksInitA_apply, cksPhiKet_apply,
          basisKet_apply]
        have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        by_cases h : mQ = 0 ∧ mP = false ∧ (q₁ = boolToQutrit a ∨ q₁ = 2)
        · rcases h with ⟨rfl, rfl, hq⟩
          simp only [ite_true]
          by_cases hk : (kQ, kP) = (q₁, false)
          · rcases Prod.mk.inj hk with ⟨hkQ, hkP⟩
            rw [hkQ, hkP]
            rcases hq with hq | hq <;> simp [hq, hhalf]
          · simp only [hk, ite_false, zero_mul, mul_zero]
            have hnot : ¬ (kP = false ∧ ((q₁ = boolToQutrit a ∧ kQ = boolToQutrit a) ∨
                (q₁ = 2 ∧ kQ = 2))) := by
              rintro ⟨rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact hk (Prod.ext (h2.trans h1.symm) rfl)
              · exact hk (Prod.ext (h2.trans h1.symm) rfl)
            by_cases hkP : kP = false
            · have hnp : ¬ ((q₁ = boolToQutrit a ∧ kQ = boolToQutrit a) ∨ (q₁ = 2 ∧ kQ = 2)) :=
                fun hp => hnot ⟨hkP, hp⟩
              simp [hnp]
            · have hne : ((0 : Fin 3), kP) ≠ (0, false) := fun heq => hkP (Prod.mk.inj heq).2
              simp [hne]
        · simp only [h, ite_false]
          by_cases hp : mP = false
          · by_cases hpair : (q₁ = boolToQutrit a ∧ kQ = boolToQutrit a) ∨ (q₁ = 2 ∧ kQ = 2)
            · have hne : (mQ, kP) ≠ (0, false) := by
                intro heq
                rcases Prod.mk.inj heq with ⟨rfl, _⟩
                rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact h ⟨rfl, hp, Or.inl h1⟩
                · exact h ⟨rfl, hp, Or.inr h1⟩
              simp [hp, hne]
            · simp [hp, hpair]
          · simp [hp]
      simp_rw [hsend]
      by_cases h : mQ = 0 ∧ mP = false ∧ (q₁ = boolToQutrit a ∨ q₁ = 2)
      · simp only [h, and_self, ite_true, ← mul_assoc]
        have hpull : (∑ y : (Fin 3 × Bool) × Fin (S.ancDim + 1),
              S.unitaryB 0 ((q₂, pA), b') y * (2⁻¹ : ℂ) *
                ((basisKet (q₁, false)).ofLp y.1 * S.initB.ofLp y.2)) =
            (2⁻¹ : ℂ) * (ψ q₁).ofLp ((q₂, pA), b') := by
          simp only [ψ, applyMat_apply, mulVec, dotProduct, prodState_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        simpa only [← mul_assoc] using hpull
      · simp [h]
    -- Compute `rotBobSuccessProb S` directly in terms of `F` and `ψ 0, ψ 1, ψ 2`!
    -- Notice: `cksMeasA.effect (some false) + cksMeasA.effect (some true)` is diagonal in `(a, pA)`
    -- projecting onto `a = pA`, while `cksMeasA.effect none` projects onto `a ≠ pA`!
    have hsum_some : cksMeasA.effect (some false) + cksMeasA.effect (some true) =
        Matrix.of fun r c => if r = c ∧ r.1.1 = r.2.2 then 1 else 0 := by
      ext ⟨⟨a₁, q₁⟩, ⟨q₂, p₁⟩⟩ ⟨⟨a₂, q₁'⟩, ⟨q₂', p₂⟩⟩
      simp only [Matrix.add_apply, cksMeasA_effect_some_false, cksMeasA_effect_some_true,
        of_apply]
      by_cases h1 : a₁ = a₂
      · by_cases h2 : p₁ = p₂
        · by_cases h3 : a₁ = p₁
          · subst h1 h2 h3
            by_cases hq : (q₁, q₂) = (q₁', q₂')
            · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; simp
            · have hne : ((a₁, q₁), (q₂, a₁)) ≠ ((a₁, q₁'), (q₂', a₁)) := by
                intro heq; apply hq
                rcases Prod.mk.inj heq with ⟨ha, hb⟩
                exact Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hb).1
              simp [hq, hne]
          · subst h1 h2; simp [h3]
        · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₂)) := fun heq =>
            h2 (Prod.mk.inj (Prod.mk.inj heq).2).2
          simp [h2, hne]
      · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₂)) := fun heq =>
          h1 (Prod.mk.inj (Prod.mk.inj heq).1).1
        simp [h1, hne]
    -- Define the two outcomes: `g = false` (Bob guesses `a = pA`) and `g = true` (`a ≠ pA`).
    -- For any `a, q₂, pA, g`: the joint prob summed over Alice's `(q₁, q₂)` is
    -- `(1/4) * ∑ q₁ ∈ {a, 2}, ∑ q₂, ∑ pA, if (a = pA ↔ g = false) then ⟨ψ(q₁)_{q₂, pA}, F g
    -- ψ(q₁)_{q₂, pA}⟩`.
    let slice : Fin 3 → Fin 3 → Bool → EuclideanSpace ℂ (Fin (S.ancDim + 1)) := fun q₁ q₂ pA =>
      WithLp.toLp 2 fun b' => (ψ q₁).ofLp ((q₂, pA), b')
    have hslice_norm : ∀ q₁ : Fin 3,
        ∑ q₂ : Fin 3, ∑ pA : Bool, ‖slice q₁ q₂ pA‖ ^ 2 = 1 := by
      intro q₁
      simp only [EuclideanSpace.norm_sq_eq, slice]
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← EuclideanSpace.norm_sq_eq,
        hnormψ q₁, one_pow]
    have hsucc : rotBobSuccessProb protocolReductionFromCKS S =
        (1 / 4) * ∑ a : Bool, ∑ q₁ : Fin 3,
          if q₁ = boolToQutrit a ∨ q₁ = 2 then
            ∑ q₂ : Fin 3, ∑ pA : Bool,
              (star (slice q₁ q₂ pA).ofLp ⬝ᵥ (F (xor a pA) *ᵥ (slice q₁ q₂ pA).ofLp)).re
          else 0 := by
      -- First rewrite `rotBobSuccessProb` by combining `some false` + `some true`.
      rw [rotBobSuccessProb_eq, Fintype.sum_option, Fintype.sum_bool]
      simp only [assertBit_some, assertBit_none]
      have hstate_eq : protocolReductionFromCKS.bobCheatState S = applyMat (liftB U1) ψMid := by
        have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
        have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
        have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
        rw [TwoPartyProtocol.bobCheatState_eq]
        dsimp only [protocolReductionFromCKS_rounds, protocolReductionFromCKS_initA,
          protocolReductionFromCKS_initM, protocolReductionFromCKS_initB,
            protocolReductionFromCKS_unitaryA, protocolReductionFromCKS_unitaryB,
              protocolReductionFromCKS_measA, protocolReductionFromCKS_measB, ψMid, U1]
        rw [runRounds_succ, runRounds_succ, runRounds_zero]
        simp only [h1, h0', h0, ↓reduceIte]
      have hpair_eval : ∀ (P_A : Matrix ((Bool × Fin 3) × (Fin 3 × Bool))
            ((Bool × Fin 3) × (Fin 3 × Bool)) ℂ) (g : Bool)
          (cond : Bool → Bool → Bool)
          (hPA : ∀ r c, P_A r c = if r = c ∧ cond r.1.1 r.2.2 = true then 1 else 0),
          ((P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ S.measB.effect g)) *
            pureState (protocolReductionFromCKS.bobCheatState S)).trace.re =
          (1 / 4) * ∑ a : Bool, ∑ q₁ : Fin 3,
            if q₁ = boolToQutrit a ∨ q₁ = 2 then
              ∑ q₂ : Fin 3, ∑ pA : Bool,
                if cond a pA = true then
                  (star (slice q₁ q₂ pA).ofLp ⬝ᵥ (F g *ᵥ (slice q₁ q₂ pA).ofLp)).re
                else 0
            else 0 := by
        intro P_A g cond hPA
        have hconj : ((P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ S.measB.effect g)) *
            pureState (applyMat (liftB U1) ψMid)).trace =
            ((P_A ⊗ₖ E1 g) * pureState ψMid).trace := by
          have hps : pureState (applyMat (liftB U1) ψMid) =
              liftB U1 * pureState ψMid * (liftB U1)ᴴ := by
            ext i j
            simp only [pureState_apply, applyMat_apply, Matrix.mul_apply, conjTranspose_apply,
              mulVec, dotProduct, star_sum, star_mul]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          have hlift : (liftB (A := (Bool × Fin 3) × (Fin 3 × Bool)) U1)ᴴ *
              (P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ S.measB.effect g)) *
              liftB U1 = P_A ⊗ₖ E1 g := by
            have hlb : ∀ V : Matrix ((Fin 3 × Bool) × Fin (S.ancDim + 1)) _ ℂ,
                liftB (A := (Bool × Fin 3) × (Fin 3 × Bool)) V = 1 ⊗ₖ V := fun V => by
              ext ⟨a₁, mb₁⟩ ⟨a₂, mb₂⟩
              simp [liftB_apply, kroneckerMap_apply, Matrix.one_apply]
            rw [liftB_conjTranspose, hlb, hlb]
            dsimp only [E1]
            rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          rw [hps, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
          rw [← Matrix.mul_assoc, hlift]
        rw [hstate_eq, hconj]
        have htr : ((P_A ⊗ₖ E1 g) * pureState ψMid).trace =
            (4⁻¹ : ℂ) * ∑ a : Bool, ∑ q₁ : Fin 3,
              if q₁ = boolToQutrit a ∨ q₁ = 2 then
                ∑ q₂ : Fin 3, ∑ pA : Bool,
                  if cond a pA = true then
                    star (slice q₁ q₂ pA).ofLp ⬝ᵥ (F g *ᵥ (slice q₁ q₂ pA).ofLp)
                  else 0
              else 0 := by
          have hflat : ((P_A ⊗ₖ E1 g) * pureState ψMid).trace =
              ∑ x : (Bool × Fin 3) × (Fin 3 × Bool),
                ∑ mb₁ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                  ∑ mb₂ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                    (if cond x.1.1 x.2.2 = true then (1 : ℂ) else 0) * E1 g mb₁ mb₂ *
                      (ψMid.ofLp (x, mb₂) * star (ψMid.ofLp (x, mb₁))) := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun mb₁ _ => ?_
            rw [Fintype.sum_prod_type]
            have hcol : ∀ y : (Bool × Fin 3) × (Fin 3 × Bool),
                (∑ mb₂ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                  (P_A ⊗ₖ E1 g) (x, mb₁) (y, mb₂) *
                    (ψMid.ofLp (y, mb₂) * star (ψMid.ofLp (x, mb₁)))) =
                if y = x then
                  ∑ mb₂ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                    (if cond x.1.1 x.2.2 = true then (1 : ℂ) else 0) * E1 g mb₁ mb₂ *
                      (ψMid.ofLp (x, mb₂) * star (ψMid.ofLp (x, mb₁)))
                else 0 := by
              intro y
              by_cases hy : y = x
              · subst hy
                simp only [ite_true, kroneckerMap_apply, hPA, true_and]
              · have hy' : x ≠ y := Ne.symm hy
                simp only [hy, ite_false]
                refine Finset.sum_eq_zero fun mb₂ _ => ?_
                simp [kroneckerMap_apply, hPA, hy']
            simp_rw [hcol]
            simp [Finset.sum_ite_eq']
          rw [hflat]
          have hx : ∀ x : (Bool × Fin 3) × (Fin 3 × Bool),
              (∑ mb₁ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                ∑ mb₂ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                  (if cond x.1.1 x.2.2 = true then (1 : ℂ) else 0) * E1 g mb₁ mb₂ *
                    (ψMid.ofLp (x, mb₂) * star (ψMid.ofLp (x, mb₁)))) =
              if (x.1.2 = boolToQutrit x.1.1 ∨ x.1.2 = 2) ∧ cond x.1.1 x.2.2 = true then
                (4⁻¹ : ℂ) * (star (slice x.1.2 x.2.1 x.2.2).ofLp ⬝ᵥ
                  (F g *ᵥ (slice x.1.2 x.2.1 x.2.2).ofLp))
              else 0 := by
            rintro ⟨⟨a₁, q₁⟩, ⟨q₂, pA₁⟩⟩
            by_cases h : (q₁ = boolToQutrit a₁ ∨ q₁ = 2) ∧ cond a₁ pA₁ = true
            · rcases h with ⟨hq, hcond⟩
              simp only [hq, hcond, and_self, ite_true, one_mul]
              rw [Fintype.sum_prod_type]
              have hm1 : ∀ m₁ : Fin 3 × Bool,
                  (∑ b₁ : Fin (S.ancDim + 1), ∑ mb₂ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                    E1 g (m₁, b₁) mb₂ *
                      (ψMid.ofLp (((a₁, q₁), (q₂, pA₁)), mb₂) *
                        star (ψMid.ofLp (((a₁, q₁), (q₂, pA₁)), m₁, b₁)))) =
                  if m₁ = (0, false) then
                    (4⁻¹ : ℂ) * (star (slice q₁ q₂ pA₁).ofLp ⬝ᵥ (F g *ᵥ (slice q₁ q₂ pA₁).ofLp))
                  else 0 := by
                rintro ⟨mQ₁, mP₁⟩
                by_cases hm : (mQ₁, mP₁) = (0, false)
                · rcases Prod.mk.inj hm with ⟨rfl, rfl⟩
                  simp only [ite_true]
                  have hinner : ∀ b₁ : Fin (S.ancDim + 1),
                      (∑ mb₂ : (Fin 3 × Bool) × Fin (S.ancDim + 1),
                        E1 g ((0, false), b₁) mb₂ *
                          (ψMid.ofLp (((a₁, q₁), (q₂, pA₁)), mb₂) *
                            star (ψMid.ofLp (((a₁, q₁), (q₂, pA₁)), (0, false), b₁)))) =
                      (4⁻¹ : ℂ) * (star ((slice q₁ q₂ pA₁).ofLp b₁) *
                        (F g *ᵥ (slice q₁ q₂ pA₁).ofLp) b₁) := by
                    intro b₁
                    rw [Fintype.sum_prod_type]
                    have hm2 : ∀ m₂ : Fin 3 × Bool,
                        (∑ b₂ : Fin (S.ancDim + 1),
                          E1 g ((0, false), b₁) (m₂, b₂) *
                            (ψMid.ofLp (((a₁, q₁), (q₂, pA₁)), m₂, b₂) *
                              star (ψMid.ofLp (((a₁, q₁), (q₂, pA₁)), (0, false), b₁)))) =
                        if m₂ = (0, false) then
                          (4⁻¹ : ℂ) * (star ((slice q₁ q₂ pA₁).ofLp b₁) *
                            (F g *ᵥ (slice q₁ q₂ pA₁).ofLp) b₁)
                        else 0 := by
                      rintro ⟨mQ₂, mP₂⟩
                      by_cases hm2' : (mQ₂, mP₂) = (0, false)
                      · rcases Prod.mk.inj hm2' with ⟨rfl, rfl⟩
                        simp only [ite_true, hψMid, hq, and_self, star_mul, star_inv₀, star_ofNat,
                          mulVec, dotProduct, slice, F, of_apply, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun b₂ _ => by ring
                      · simp only [hm2', ite_false]
                        refine Finset.sum_eq_zero fun b₂ _ => ?_
                        have hnot : ¬ (mQ₂ = 0 ∧ mP₂ = false ∧ (q₁ = boolToQutrit a₁ ∨ q₁ = 2)) :=
                          fun ⟨h1, h2, _⟩ => hm2' (Prod.ext h1 h2)
                        simp [hψMid, hnot]
                    simp_rw [hm2]
                    simp [Finset.sum_ite_eq']
                  simp_rw [hinner]
                  rw [← Finset.mul_sum]
                  rfl
                · simp only [hm, ite_false]
                  refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun mb₂ _ => ?_
                  have hnot : ¬ (mQ₁ = 0 ∧ mP₁ = false ∧ (q₁ = boolToQutrit a₁ ∨ q₁ = 2)) :=
                    fun ⟨h1, h2, _⟩ => hm (Prod.ext h1 h2)
                  simp [hψMid, hnot]
              simp_rw [hm1]
              simp [Finset.sum_ite_eq']
            · simp only [h, ite_false]
              refine Finset.sum_eq_zero fun mb₁ _ => Finset.sum_eq_zero fun mb₂ _ => ?_
              by_cases hcond : cond a₁ pA₁ = true
              · have hq : ¬ (q₁ = boolToQutrit a₁ ∨ q₁ = 2) := fun hq => h ⟨hq, hcond⟩
                rcases mb₁ with ⟨⟨mQ₁, mP₁⟩, b₁⟩
                simp [hψMid, hq]
              · simp [hcond]
          simp_rw [hx]
          simp only [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          by_cases hq : q₁ = boolToQutrit a ∨ q₁ = 2
          · simp only [hq, true_and, ite_true, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            refine Finset.sum_congr rfl fun pA _ => by split_ifs <;> simp
          · simp [hq]
        rw [htr]
        simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat, Complex.inv_im, Complex.re_sum]
        have hre_if : ∀ (a : Bool) (q₁ : Fin 3),
            (if q₁ = boolToQutrit a ∨ q₁ = 2 then
              ∑ q₂ : Fin 3, ∑ pA : Bool,
                if cond a pA = true then
                  star (slice q₁ q₂ pA).ofLp ⬝ᵥ (F g *ᵥ (slice q₁ q₂ pA).ofLp) else 0
            else 0).re =
            if q₁ = boolToQutrit a ∨ q₁ = 2 then
              ∑ q₂ : Fin 3, ∑ pA : Bool,
                if cond a pA = true then
                  (star (slice q₁ q₂ pA).ofLp ⬝ᵥ (F g *ᵥ (slice q₁ q₂ pA).ofLp)).re else 0
            else 0 := by
          intro a q₁
          split_ifs
          · rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun pA _ => ?_
            split_ifs <;> simp
          · simp
        simp_rw [hre_if]
        ring
      have hnone := hpair_eval (cksMeasA.effect none) true (fun a pA => a != pA) (fun r c => by
        simp [cksMeasA_effect_none])
      have hsome := hpair_eval (cksMeasA.effect (some false) + cksMeasA.effect (some true)) false
        (fun a pA => a == pA) (fun r c => by
          simpa using congrFun (congrFun hsum_some r) c)
      have hadd_some :
          protocolReductionFromCKS.bobCheatProb S (some true) false +
          protocolReductionFromCKS.bobCheatProb S (some false) false =
          (((cksMeasA.effect (some false) + cksMeasA.effect (some true)) ⊗ₖ
            ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ S.measB.effect false)) *
            pureState (protocolReductionFromCKS.bobCheatState S)).trace.re := by
        simp only [TwoPartyProtocol.bobCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
          jointPOVM_effect]
        rw [add_comm, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker]
      rw [hadd_some, hsome]
      have hnone_eq : protocolReductionFromCKS.bobCheatProb S none true =
          ((cksMeasA.effect none ⊗ₖ
            ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ S.measB.effect true)) *
            pureState (protocolReductionFromCKS.bobCheatState S)).trace.re := by
        simp only [TwoPartyProtocol.bobCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
          jointPOVM_effect]
      rw [hnone_eq, hnone, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      by_cases hq : q₁ = boolToQutrit a ∨ q₁ = 2
      · simp only [hq, ite_true, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        refine Finset.sum_congr rfl fun pA _ => ?_
        cases a <;> cases pA <;> simp
      · simp [hq]
    -- Now bound `hsucc`! Notice the `q₁ = 2` terms for `a = false` and `a = true` have
    -- complementary `xor a pA` (`pA` vs `!pA`), so they sum to `‖slice 2 q₂ pA‖^2`!
    -- And the `q₁ = 0` and `q₁ = 1` terms are each `≤ ‖slice q₁ q₂ pA‖^2`!
    rw [hsucc]
    have hnn : ∀ (g : Bool) (v : EuclideanSpace ℂ (Fin (S.ancDim + 1))),
        0 ≤ (star v.ofLp ⬝ᵥ (F g *ᵥ v.ofLp)).re := by
      intro g v
      have h := (hF_psd g).dotProduct_mulVec_nonneg v.ofLp
      rw [Complex.nonneg_iff] at h
      exact h.1
    have hsum_F : ∀ v : EuclideanSpace ℂ (Fin (S.ancDim + 1)),
        (star v.ofLp ⬝ᵥ (F false *ᵥ v.ofLp)).re + (star v.ofLp ⬝ᵥ (F true *ᵥ v.ofLp)).re =
        ‖v‖ ^ 2 := by
      intro v
      rw [← Complex.add_re, ← dotProduct_add, ← add_mulVec, hF_sum, one_mulVec,
        EuclideanSpace.norm_sq_eq]
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hle_norm : ∀ (g : Bool) (v : EuclideanSpace ℂ (Fin (S.ancDim + 1))),
        (star v.ofLp ⬝ᵥ (F g *ᵥ v.ofLp)).re ≤ ‖v‖ ^ 2 := by
      intro g v
      cases g
      · linarith [hnn true v, hsum_F v]
      · linarith [hnn false v, hsum_F v]
    rw [Fintype.sum_bool]
    simp only [Fin.sum_univ_three, boolToQutrit_false, boolToQutrit_true]
    simp only [show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      or_false, or_true, ite_true, ite_false, zero_add, add_zero]
    have h0_le : ∑ q₂ : Fin 3, ∑ pA : Bool,
        (star (slice 0 q₂ pA).ofLp ⬝ᵥ (F (xor false pA) *ᵥ (slice 0 q₂ pA).ofLp)).re ≤ 1 := by
      calc _ ≤ ∑ q₂ : Fin 3, ∑ pA : Bool, ‖slice 0 q₂ pA‖ ^ 2 :=
            Finset.sum_le_sum fun q₂ _ => Finset.sum_le_sum fun pA _ => hle_norm _ _
        _ = 1 := hslice_norm 0
    have h1_le : ∑ q₂ : Fin 3, ∑ pA : Bool,
        (star (slice 1 q₂ pA).ofLp ⬝ᵥ (F (xor true pA) *ᵥ (slice 1 q₂ pA).ofLp)).re ≤ 1 := by
      calc _ ≤ ∑ q₂ : Fin 3, ∑ pA : Bool, ‖slice 1 q₂ pA‖ ^ 2 :=
            Finset.sum_le_sum fun q₂ _ => Finset.sum_le_sum fun pA _ => hle_norm _ _
        _ = 1 := hslice_norm 1
    have h2_eq :
        (∑ q₂ : Fin 3, ∑ pA : Bool,
          (star (slice 2 q₂ pA).ofLp ⬝ᵥ (F (xor true pA) *ᵥ (slice 2 q₂ pA).ofLp)).re) +
        (∑ q₂ : Fin 3, ∑ pA : Bool,
          (star (slice 2 q₂ pA).ofLp ⬝ᵥ (F (xor false pA) *ᵥ (slice 2 q₂ pA).ofLp)).re) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm2 : ∀ q₂ : Fin 3,
          (∑ pA : Bool,
            (star (slice 2 q₂ pA).ofLp ⬝ᵥ (F (xor true pA) *ᵥ (slice 2 q₂ pA).ofLp)).re) +
          (∑ pA : Bool,
            (star (slice 2 q₂ pA).ofLp ⬝ᵥ (F (xor false pA) *ᵥ (slice 2 q₂ pA).ofLp)).re) =
          ∑ pA : Bool, ‖slice 2 q₂ pA‖ ^ 2 := by
        intro q₂
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun pA _ => ?_
        cases pA
        · simp only [Bool.xor_false]
          rw [add_comm]
          exact hsum_F _
        · simp only [Bool.xor_true, Bool.not_true]
          exact hsum_F _
      simp_rw [hterm2]
      exact hslice_norm 2
    simp only [Fin.sum_univ_three] at h0_le h1_le h2_eq
    linarith
  · -- Achievability of `3/4`: Bob copies the received qutrit `mQ` into `B' = Fin 3`, leaves
    -- `p = false`, and outputs `g = true` if `mQ = 1`, else `g = false` (`main.tex:785-786`).
    let copyQ : ((Fin 3 × Bool) × Fin 3) ≃ ((Fin 3 × Bool) × Fin 3) :=
      { toFun := fun x => (x.1, x.2 + x.1.1)
        invFun := fun x => (x.1, x.2 - x.1.1)
        left_inv := by rintro ⟨⟨q, m⟩, b⟩; simp
        right_inv := by rintro ⟨⟨q, m⟩, b⟩; simp }
    let measB' : POVM Bool (Fin 3) := (POVM.basis (ι := Fin 3)).map (fun q => decide (q = 1))
    let S := CheatingBob.ofFintype protocolReductionFromCKS (Fin 3) (basisKet (0 : Fin 3))
      (norm_basisKet 0) (fun r => if r = 0 then permUnitary copyQ else 1)
      (fun r => by
        by_cases h : r = 0
        · simp only [h, ite_true]; exact permUnitary_mem_unitaryGroup _
        · simp only [h, ite_false]; exact one_mem _) measB'
    have hS : rotBobSuccessProb protocolReductionFromCKS S = 3 / 4 := by
      have hst : ∀ (a : Bool) (q₁ q₂ : Fin 3) (pA : Bool) (mQ : Fin 3) (mP : Bool) (b : Fin 3),
          (runRounds 2 protocolReductionFromCKS.unitaryA
            (fun r => if r = 0 then permUnitary copyQ else 1)
            (prodState cksInitA (prodState (basisKet ((0 : Fin 3),
              false)) (basisKet (0 : Fin 3))))).ofLp
            (((a, q₁), (q₂, pA)), (mQ, mP), b) =
          if mQ = 0 ∧ mP = false ∧ pA = false ∧ b = q₂ then
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (cksPhiKet a).ofLp (q₁, q₂)
          else 0 := by
        intro a q₁ q₂ pA mQ mP b
        have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
        have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
        have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
        rw [runRounds_succ, runRounds_succ, runRounds_zero]
        dsimp only [protocolReductionFromCKS_rounds, protocolReductionFromCKS_initA,
          protocolReductionFromCKS_initM, protocolReductionFromCKS_initB,
            protocolReductionFromCKS_unitaryA, protocolReductionFromCKS_unitaryB,
              protocolReductionFromCKS_measA, protocolReductionFromCKS_measB]
        simp only [h1, h0', h0, ↓reduceIte, liftB_one, applyMat_one]
        rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
          applyMat_liftA_permUnitary_apply]
        simp only [cksAliceRecvEquiv_symm_apply, copyQ,
          cksAliceSendEquiv_symm_apply, Equiv.coe_fn_symm_mk,
          prodState_apply, cksInitA_apply, basisKet_apply]
        by_cases hc : mQ = 0 ∧ mP = false ∧ pA = false ∧ b = q₂
        · rcases hc with ⟨rfl, rfl, rfl, rfl⟩
          simp
        · simp only [hc, ite_false]
          have hnot : ¬ (mP = false ∧ (mQ, pA) = (0, false) ∧ b - q₂ = 0) := by
            rintro ⟨rfl, heq, hsub⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact hc ⟨rfl, rfl, rfl, sub_eq_zero.mp hsub⟩
          by_cases hmP : mP = false
          · by_cases hm : (mQ, pA) = (0, false)
            · have hb : b - q₂ ≠ 0 := fun hb => hnot ⟨hmP, hm, hb⟩
              simp [hmP, hm, hb]
            · simp [hmP, hm]
          · simp [hmP]
      -- Use `bobCheatProb_ofFintype` and `cksMeasA`!
      rw [rotBobSuccessProb_eq, Fintype.sum_option, Fintype.sum_bool]
      simp only [assertBit_some, assertBit_none]
      have hsum_some : cksMeasA.effect (some false) + cksMeasA.effect (some true) =
          Matrix.of fun r c => if r = c ∧ r.1.1 = r.2.2 then 1 else 0 := by
        ext ⟨⟨a₁, q₁⟩, ⟨q₂, p₁⟩⟩ ⟨⟨a₂, q₁'⟩, ⟨q₂', p₂⟩⟩
        simp only [Matrix.add_apply, cksMeasA_effect_some_false, cksMeasA_effect_some_true,
          of_apply]
        by_cases h1 : a₁ = a₂
        · by_cases h2 : p₁ = p₂
          · by_cases h3 : a₁ = p₁
            · subst h1 h2 h3
              by_cases hq : (q₁, q₂) = (q₁', q₂')
              · rcases Prod.mk.inj hq with ⟨rfl, rfl⟩; simp
              · have hne : ((a₁, q₁), (q₂, a₁)) ≠ ((a₁, q₁'), (q₂', a₁)) := by
                  intro heq; apply hq
                  rcases Prod.mk.inj heq with ⟨ha, hb⟩
                  exact Prod.ext (Prod.mk.inj ha).2 (Prod.mk.inj hb).1
                simp [hq, hne]
            · subst h1 h2; simp [h3]
          · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₂)) := fun heq =>
              h2 (Prod.mk.inj (Prod.mk.inj heq).2).2
            simp [h2, hne]
        · have hne : ((a₁, q₁), (q₂, p₁)) ≠ ((a₂, q₁'), (q₂', p₂)) := fun heq =>
            h1 (Prod.mk.inj (Prod.mk.inj heq).1).1
          simp [h1, hne]
      set ψf := runRounds 2 protocolReductionFromCKS.unitaryA
        (fun r => if r = 0 then permUnitary copyQ else 1)
        (prodState cksInitA (prodState (basisKet ((0 : Fin 3), false)) (basisKet (0 : Fin 3))))
      have heval : ∀ (P_A : Matrix ((Bool × Fin 3) × (Fin 3 × Bool))
            ((Bool × Fin 3) × (Fin 3 × Bool)) ℂ) (g : Bool)
          (cond : Bool → Bool → Bool)
          (hPA : ∀ r c, P_A r c = if r = c ∧ cond r.1.1 r.2.2 = true then 1 else 0),
          ((P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect g)) *
            pureState ψf).trace.re =
          ∑ a : Bool, ∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
            if cond a false = true ∧ decide (q₂ = 1) = g then
              (1 / 2) * ‖(cksPhiKet a).ofLp (q₁, q₂)‖ ^ 2
            else 0 := by
        intro P_A g cond hPA
        have hhalf : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (by norm_num)]
          norm_num
        have htr : ((P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect g)) *
            pureState ψf).trace =
            ∑ a : Bool, ∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
              if cond a false = true ∧ decide (q₂ = 1) = g then
                (2⁻¹ : ℂ) * ((cksPhiKet a).ofLp (q₁, q₂) * star ((cksPhiKet a).ofLp (q₁, q₂)))
              else 0 := by
          have hdiag_flat : ∀ x : ((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin 3),
              ∑ y : ((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin 3),
                (P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect g)) x y *
                (ψf.ofLp y * star (ψf.ofLp x)) =
              if x.1.2.2 = false ∧ x.2.1.1 = 0 ∧ x.2.1.2 = false ∧ x.2.2 = x.1.2.1 ∧
                  cond x.1.1.1 false = true ∧ decide (x.1.2.1 = 1) = g then
                (2⁻¹ : ℂ) * ((cksPhiKet x.1.1.1).ofLp (x.1.1.2, x.1.2.1) *
                  star ((cksPhiKet x.1.1.1).ofLp (x.1.1.2, x.1.2.1)))
              else 0 := by
            rintro ⟨⟨⟨a₁, q₁⟩, ⟨q₂, pA₁⟩⟩, ⟨⟨mQ₁, mP₁⟩, b₁⟩⟩
            have hinner : ∀ y : ((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin 3),
                (P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect g))
                  (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), b₁)) y *
                  (ψf.ofLp y * star (ψf.ofLp (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), b₁)))) =
                if y = (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), b₁)) then
                  (if cond a₁ pA₁ = true ∧ decide (b₁ = 1) = g then (1 : ℂ) else 0) *
                  (ψf.ofLp (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), b₁)) *
                    star (ψf.ofLp (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), b₁))))
                else 0 := by
              intro y
              by_cases hy : y = (((a₁, q₁), (q₂, pA₁)), ((mQ₁, mP₁), b₁))
              · subst hy
                simp only [ite_true, kroneckerMap_apply, hPA, Matrix.one_apply, measB',
                  povm_basis_map_effect]
                by_cases hcg : cond a₁ pA₁ = true ∧ decide (b₁ = 1) = g
                · simp [hcg.1, hcg.2]
                · by_cases hc : cond a₁ pA₁ = true
                  · have hg : decide (b₁ = 1) ≠ g := fun hg => hcg ⟨hc, hg⟩
                    simp [hc, hg]
                  · simp [hc]
              · simp only [hy, ite_false, kroneckerMap_apply, hPA, Matrix.one_apply]
                have hne : ¬ (((a₁, q₁), (q₂, pA₁)) = y.1 ∧ (mQ₁, mP₁) = y.2.1 ∧ b₁ = y.2.2) := by
                  rintro ⟨h1, h2, h3⟩
                  exact hy (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
                by_cases h1 : ((a₁, q₁), (q₂, pA₁)) = y.1
                · by_cases h2 : (mQ₁, mP₁) = y.2.1
                  · have h3 : b₁ ≠ y.2.2 := fun h3 => hne ⟨h1, h2, h3⟩
                    simp [measB', povm_basis_map_effect, h3]
                  · simp [h2]
                · simp [h1]
            simp_rw [hinner]
            rw [Finset.sum_ite_eq']
            simp only [Finset.mem_univ, ite_true, hst]
            by_cases h : pA₁ = false ∧ mQ₁ = 0 ∧ mP₁ = false ∧ b₁ = q₂ ∧ cond a₁ false = true ∧
                decide (q₂ = 1) = g
            · rcases h with ⟨rfl, rfl, rfl, rfl, hcond, hg⟩
              simp only [and_self, hcond, hg, ite_true, one_mul, star_mul]
              calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (cksPhiKet a₁).ofLp (q₁, b₁) *
                    (star ((cksPhiKet a₁).ofLp (q₁, b₁)) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                  = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      ((cksPhiKet a₁).ofLp (q₁, b₁) * star ((cksPhiKet a₁).ofLp (q₁, b₁))) := by
                    ring
                _ = _ := by rw [hhalf]
            · simp only [h, ite_false]
              by_cases h1 : mQ₁ = 0 ∧ mP₁ = false ∧ pA₁ = false ∧ b₁ = q₂
              · rcases h1 with ⟨rfl, rfl, rfl, rfl⟩
                have h2 : ¬ (cond a₁ false = true ∧ decide (b₁ = 1) = g) := fun ⟨hc, hg⟩ =>
                  h ⟨rfl, rfl, rfl, rfl, hc, hg⟩
                simp [h2]
              · simp [h1]
          calc ((P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect g)) *
                pureState ψf).trace
              = ∑ x : ((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin 3),
                  ∑ y : ((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin 3),
                    (P_A ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect g)) x y *
                    (ψf.ofLp y * star (ψf.ofLp x)) := by
                simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
            _ = ∑ x : ((Bool × Fin 3) × (Fin 3 × Bool)) × ((Fin 3 × Bool) × Fin 3),
                  if x.1.2.2 = false ∧ x.2.1.1 = 0 ∧ x.2.1.2 = false ∧ x.2.2 = x.1.2.1 ∧
                      cond x.1.1.1 false = true ∧ decide (x.1.2.1 = 1) = g then
                    (2⁻¹ : ℂ) * ((cksPhiKet x.1.1.1).ofLp (x.1.1.2, x.1.2.1) *
                      star ((cksPhiKet x.1.1.1).ofLp (x.1.1.2, x.1.2.1)))
                  else 0 := Finset.sum_congr rfl fun x _ => hdiag_flat x
            _ = _ := by
                simp only [Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun q₁ _ =>
                  Finset.sum_congr rfl fun q₂ _ => ?_
                have hp1 : ∀ pA₁ : Bool,
                    (∑ mQ₁ : Fin 3, ∑ mP₁ : Bool, ∑ b₁ : Fin 3,
                      if pA₁ = false ∧ mQ₁ = 0 ∧ mP₁ = false ∧ b₁ = q₂ ∧ cond a₁ false = true ∧
                          decide (q₂ = 1) = g then
                        (2⁻¹ : ℂ) * ((cksPhiKet a₁).ofLp (q₁, q₂) *
                          star ((cksPhiKet a₁).ofLp (q₁, q₂)))
                      else 0) =
                    if pA₁ = false then
                      if cond a₁ false = true ∧ decide (q₂ = 1) = g then
                        (2⁻¹ : ℂ) * ((cksPhiKet a₁).ofLp (q₁, q₂) *
                          star ((cksPhiKet a₁).ofLp (q₁, q₂)))
                      else 0
                    else 0 := by
                  intro pA₁
                  cases pA₁
                  · simp only [true_and, ite_true]
                    have hm1 : ∀ mQ₁ : Fin 3,
                        (∑ mP₁ : Bool, ∑ b₁ : Fin 3,
                          if mQ₁ = 0 ∧ mP₁ = false ∧ b₁ = q₂ ∧ cond a₁ false = true ∧
                              decide (q₂ = 1) = g then
                            (2⁻¹ : ℂ) * ((cksPhiKet a₁).ofLp (q₁, q₂) *
                              star ((cksPhiKet a₁).ofLp (q₁, q₂))) else 0) =
                        if mQ₁ = 0 then
                          if cond a₁ false = true ∧ decide (q₂ = 1) = g then
                            (2⁻¹ : ℂ) * ((cksPhiKet a₁).ofLp (q₁, q₂) *
                              star ((cksPhiKet a₁).ofLp (q₁, q₂))) else 0
                        else 0 := by
                      intro mQ₁
                      by_cases h0 : mQ₁ = 0
                      · subst h0
                        simp only [true_and, ite_true]
                        have hm2 : ∀ mP₁ : Bool,
                            (∑ b₁ : Fin 3,
                              if mP₁ = false ∧ b₁ = q₂ ∧ cond a₁ false = true ∧
                                  decide (q₂ = 1) = g then
                                (2⁻¹ : ℂ) * ((cksPhiKet a₁).ofLp (q₁, q₂) *
                                  star ((cksPhiKet a₁).ofLp (q₁, q₂))) else 0) =
                            if mP₁ = false then
                              if cond a₁ false = true ∧ decide (q₂ = 1) = g then
                                (2⁻¹ : ℂ) * ((cksPhiKet a₁).ofLp (q₁, q₂) *
                                  star ((cksPhiKet a₁).ofLp (q₁, q₂))) else 0
                            else 0 := by
                          intro mP₁
                          cases mP₁
                          · simp only [true_and, ite_true]
                            by_cases hcg : cond a₁ false = true ∧ decide (q₂ = 1) = g
                            · simp [hcg, Finset.sum_ite_eq']
                            · simp [hcg]
                          · simp
                        simp_rw [hm2]; simp
                      · simp [h0]
                    simp_rw [hm1]; simp [Finset.sum_ite_eq']
                  · simp
                simp_rw [hp1]; simp
        rw [htr, Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        split_ifs
        · rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
          simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
            Complex.normSq_ofNat, Complex.inv_im, Complex.ofReal_re, Complex.ofReal_im]
          ring
        · simp
      have hnone_prob : protocolReductionFromCKS.bobCheatProb S none true =
          ((cksMeasA.effect none ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
            measB'.effect true)) * pureState ψf).trace.re := by
        rw [TwoPartyProtocol.bobCheatProb_ofFintype, jointProb_eq_densityProb, POVM.densityProb,
          jointPOVM_effect]
      have hsome_prob : protocolReductionFromCKS.bobCheatProb S (some true) false +
          protocolReductionFromCKS.bobCheatProb S (some false) false =
          (((cksMeasA.effect (some false) + cksMeasA.effect (some true)) ⊗ₖ
            ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ measB'.effect false)) *
            pureState ψf).trace.re := by
        rw [TwoPartyProtocol.bobCheatProb_ofFintype, TwoPartyProtocol.bobCheatProb_ofFintype,
          jointProb_eq_densityProb, jointProb_eq_densityProb, POVM.densityProb, POVM.densityProb,
          jointPOVM_effect, jointPOVM_effect]
        rw [add_comm, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker]
      rw [hnone_prob, hsome_prob,
        heval (cksMeasA.effect none) true (fun a pA => a != pA)
          (fun _ _ => by simp [
            cksMeasA_effect_none]),
        heval (cksMeasA.effect (some false) + cksMeasA.effect (some true)) false
          (fun a pA => a == pA) (fun r c => by simpa using congrFun (congrFun hsum_some r) c)]
      simp only [Fintype.sum_bool, Fin.sum_univ_three, cksPhiKet_apply, boolToQutrit_false,
        boolToQutrit_true]
      simp
      norm_num
    exact hS ▸ rotBobSuccessProb_le_cheatingProb protocolReductionFromCKS S

/-- Lemma 1.5 (`lemma:ROTWithCKS`, `main.tex:441-443`): complete security summary for Protocol 3:
`P_A^* = cos²(π/8) = (2 + √2)/4`, `P_B^* = 3/4`, `γ_A = (2 + √2)/3 ∈ (1.138, 1.139)`,
`γ_B = 3/2`, and `γ = 3/2`. -/
theorem protocolReductionFromCKS_security :
    rotAliceCheatingProb protocolReductionFromCKS = Real.cos (Real.pi / 8) ^ 2 ∧
    rotBobCheatingProb protocolReductionFromCKS = 3 / 4 ∧
    rotGammaA protocolReductionFromCKS = (2 + Real.sqrt 2) / 3 ∧
    (1.138 < rotGammaA protocolReductionFromCKS ∧ rotGammaA protocolReductionFromCKS < 1.139) ∧
    rotGammaB protocolReductionFromCKS = 3 / 2 ∧
    rotGamma protocolReductionFromCKS = 3 / 2 := by
  have hA := protocolReductionFromCKS_aliceCheatingProb
  have hB := protocolReductionFromCKS_bobCheatingProb
  have hcos := cos_sq_pi_div_eight
  have hgammaA : rotGammaA protocolReductionFromCKS = (2 + Real.sqrt 2) / 3 := by
    rw [rotGammaA_eq, hA, hcos]; ring
  have hgammaB : rotGammaB protocolReductionFromCKS = 3 / 2 := by
    rw [rotGammaB_eq, hB]; norm_num
  have hsqrt_lo : (1.414 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 2 < (1.415 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hgamma : rotGamma protocolReductionFromCKS = 3 / 2 := by
    rw [rotGamma_eq, hgammaA, hgammaB]
    exact max_eq_right (by linarith)
  exact ⟨hA, hB, hgammaA, ⟨by linarith, by linarith⟩, hgammaB, hgamma⟩


end Papers.arxiv_2507_04015
