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

/-!
# Lemma 1.8 Part 1: Dishonest Alice in Protocol 5 (`main.tex:575-583, 847-857`)

Proves the exact cheating probability for dishonest Alice targeting `HEADS` (`0`, i.e., `false`) in
Protocol 5 (`redRabinToCF P`):

* `redRabinToCF_aliceCheatingProb`:
  `cfAliceCheatingProb (redRabinToCF P) false = 1 / 2 + (1 / 2) * rotAliceCheatingProb P`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Reusable Helpers for Cheating Alice in Protocol 5 -/

private noncomputable def redInitM (P : ROTProtocol) : EuclideanSpace ℂ (RedCFM P) :=
  prodState (prodState P.initM (basisKet false)) (basisKet (false, none))

private noncomputable def redInitB (P : ROTProtocol) : EuclideanSpace ℂ (RedCFB P) :=
  prodState (prodState P.initB P.initM)
    (prodState (prodState (basisKet false) plusKet) (basisKet (false, none)))

private theorem redCFBobOut_false_iff (y : Bool) (p : Bool × Option Bool) :
    (if redCFConsistent y p.1 p.2 then some (xor p.1 false) else none) = some false ↔
      p = (false, some y) := by
  rcases p with ⟨a, g⟩
  cases g with
  | none => cases y <;> cases a <;> decide
  | some v => cases y <;> cases a <;> cases v <;> decide

private theorem redCFBobOut_eq_val {P : ROTProtocol} (b : P.B) (m_t : P.M) (y b_c : Bool)
    (p : Bool × Option Bool) :
    redCFBobOut (P := P) ((b, m_t), ((y, b_c), p)) =
      if redCFConsistent y p.1 p.2 then some (xor p.1 b_c) else none :=
  rfl

private theorem expand_redCFB_sum {P : ROTProtocol} {α : Type*} [AddCommMonoid α]
    (F : RedCFB P → α) :
    (∑ p : RedCFB P, F p) =
    ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool, ∑ b_ag : Bool × Option Bool,
      F ((b, m_t), ((y, b_c), b_ag)) := by
  rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext bm; rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m_t _ => ?_
  rw [Fintype.sum_prod_type]

private theorem expand_redCF_sum {P : ROTProtocol} {A' : Type} [Fintype A']
    (F : A' × (RedCFM P × RedCFB P) → ℝ) :
    (∑ p : A' × (RedCFM P × RedCFB P), F p) =
    ∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool,
      ∑ b_ag : Bool × Option Bool,
      F (a', (m_all, ((b, m_t), ((y, b_c), b_ag)))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m_all _ => expand_redCFB_sum _

/-! ### Factored Sub-Lemmas for Cheating Alice Upper Bound -/

private theorem redRabinToCF_alice_branch_norm (P : ROTProtocol) {A' : Type} [Fintype A']
    [DecidableEq A'] (uA_S : Fin (P.rounds + 2) → Matrix (A' × RedCFM P) (A' × RedCFM P) ℂ)
    (huA_S : ∀ k, uA_S k ∈ unitaryGroup (A' × RedCFM P) ℂ)
    (ψ_mid : EuclideanSpace ℂ (A' × (RedCFM P × RedCFB P)))
    (ψ_S0 : EuclideanSpace ℂ ((A' × (Bool × (Bool × Option Bool))) × (P.M × P.B)))
    (hnormS0 : ‖ψ_S0‖ ^ 2 = 1)
    (hmid_eq : ∀ (a' : A') (m : P.M) (m_b : Bool) (m_ag : Bool × Option Bool)
      (b : P.B) (m_t : P.M) (y b_c : Bool) (b_ag : Bool × Option Bool),
      ψ_mid.ofLp (a', (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
      ψ_S0.ofLp ((a', m_b, m_ag), m_t, b) * P.initM.ofLp m *
        (if y = false ∧ b_ag = (false, none) then plusKet.ofLp b_c else 0))
    (b₀ : Bool) :
    let ψ_fin :=
      applyMat (liftB (redUnitaryB P ⟨P.rounds + 1, by omega⟩))
        (applyMat (liftA (uA_S ⟨P.rounds + 1, by omega⟩))
          (applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
            (applyMat (liftA (uA_S ⟨P.rounds, by omega⟩)) ψ_mid)))
    (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
      ∑ b_ag : Bool × Option Bool,
      ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, b₀), b_ag))))‖ ^ 2) = 1 / 2 := by
  intro ψ_fin
  let projB : Matrix (RedCFB P) (RedCFB P) ℂ :=
    ((POVM.basis (ι := RedCFB P)).map (fun p : RedCFB P => p.2.1.2)).effect b₀
  let P_op : Matrix (A' × (RedCFM P × RedCFB P)) (A' × (RedCFM P × RedCFB P)) ℂ :=
    (1 : Matrix A' A' ℂ) ⊗ₖ ((1 : Matrix (RedCFM P) (RedCFM P) ℂ) ⊗ₖ projB)
  have hP_entry : ∀ (a₁ a₂ : A') (m₁ m₂ : RedCFM P) (b₁ b₂ : RedCFB P),
      P_op (a₁, m₁, b₁) (a₂, m₂, b₂) =
        if a₁ = a₂ ∧ m₁ = m₂ ∧ b₁ = b₂ ∧ b₁.2.1.2 = b₀ then 1 else 0 := by
    intro a₁ a₂ m₁ m₂ b₁ b₂
    simp only [P_op, kroneckerMap_apply, Matrix.one_apply, projB, povm_basis_map_effect]
    by_cases ha : a₁ = a₂ <;> by_cases hm : m₁ = m₂ <;> by_cases hb : b₁ = b₂ <;>
      by_cases hbc : b₁.2.1.2 = b₀ <;> simp [ha, hm, hb, hbc]
  have hP_mul : ∀ M : Matrix (A' × (RedCFM P × RedCFB P)) (A' × (RedCFM P × RedCFB P)) ℂ,
      (∀ x y, M x y ≠ 0 → x.2.2.2.1.2 = y.2.2.2.1.2) → P_op * M = M * P_op := fun M hM => by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext a'; rw [Fintype.sum_prod_type]
    conv_rhs => arg 2; ext a'; rw [Fintype.sum_prod_type]
    simp_rw [hP_entry]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single m₁]
      · rw [Finset.sum_eq_single b₁]
        · symm
          rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single m₂]
            · rw [Finset.sum_eq_single b₂]
              · by_cases h0 : M (a₁, m₁, b₁) (a₂, m₂, b₂) = 0
                · simp [h0]
                · have heq := hM (a₁, m₁, b₁) (a₂, m₂, b₂) h0
                  dsimp only at heq
                  by_cases hbc : b₁.2.1.2 = b₀ <;> simp [hbc, ← heq]
              · intro z _ hne; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro z _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro z _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_pres : ∀ U : Matrix (A' × (RedCFM P × RedCFB P)) (A' × (RedCFM P × RedCFB P)) ℂ,
      (∀ X, Uᴴ * U * X = X) → P_op * U = U * P_op →
      ∀ φ : EuclideanSpace ℂ (A' × (RedCFM P × RedCFB P)),
        (P_op * pureState (applyMat U φ)).trace.re = (P_op * pureState φ).trace.re := by
    intro U hU hcomm φ
    rw [pureState_applyMat_sdp]
    congr 1
    calc (P_op * (U * pureState φ * Uᴴ)).trace
        = (Uᴴ * (P_op * U) * pureState φ).trace := by
          rw [← Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * P_op) * pureState φ).trace := by rw [hcomm]
      _ = (Uᴴ * U * (P_op * pureState φ)).trace := by simp only [Matrix.mul_assoc]
      _ = (P_op * pureState φ).trace := by rw [hU]
  have hliftA_cancel : ∀ U : Matrix (A' × RedCFM P) (A' × RedCFM P) ℂ,
      U ∈ unitaryGroup (A' × RedCFM P) ℂ →
      ∀ X : Matrix (A' × (RedCFM P × RedCFB P)) (A' × (RedCFM P × RedCFB P)) ℂ,
        (liftA U)ᴴ * liftA U * X = X := fun U hU X =>
    liftA_mul_conjTranspose_cancel U hU X
  have hliftB_cancel : ∀ V : Matrix (RedCFM P × RedCFB P) (RedCFM P × RedCFB P) ℂ,
      V ∈ unitaryGroup (RedCFM P × RedCFB P) ℂ →
      ∀ X : Matrix (A' × (RedCFM P × RedCFB P)) (A' × (RedCFM P × RedCFB P)) ℂ,
        (liftB V)ᴴ * liftB V * X = X := fun V hV X =>
    liftB_mul_conjTranspose_cancel V hV X
  have hA_pres : ∀ U : Matrix (A' × RedCFM P) (A' × RedCFM P) ℂ,
      ∀ x y : A' × (RedCFM P × RedCFB P), liftA U x y ≠ 0 → x.2.2.2.1.2 = y.2.2.2.1.2 := by
    intro U ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩ hne
    simp only [liftA_apply, ne_eq, ite_eq_right_iff, not_forall] at hne
    exact congrArg (fun b : RedCFB P => b.2.1.2) hne.1
  have hB_pres1 : ∀ x y : A' × (RedCFM P × RedCFB P),
      liftB (redUnitaryB P ⟨P.rounds, by omega⟩) x y ≠ 0 → x.2.2.2.1.2 = y.2.2.2.1.2 := by
    intro ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩ hne
    simp only [liftB_apply, ne_eq, ite_eq_right_iff, not_forall] at hne
    have hUB : redUnitaryB P ⟨P.rounds, by omega⟩ =
        permUnitary (redPermBCoin P) *
          embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false) := by
      simp [redUnitaryB_eq]
    have hne' := hne.2
    rw [hUB, Matrix.mul_apply] at hne'
    rcases Finset.exists_ne_zero_of_sum_ne_zero hne' with ⟨z, _, hz⟩
    have h1 : permUnitary (redPermBCoin P) (m₁, b₁) z ≠ 0 := left_ne_zero_of_mul hz
    have h2 : embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false) z (m₂, b₂) ≠ 0 :=
      right_ne_zero_of_mul hz
    simp only [permUnitary_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at h1
    simp only [embedUnitary_apply, ne_eq, ite_eq_right_iff, not_forall] at h2
    have hbc1 : z.2.2.1.2 = b₁.2.1.2 :=
      congrArg (fun p : RedCFM P × RedCFB P => p.2.2.1.2) h1
    have hbc2 : z.2.2.1.2 = b₂.2.1.2 :=
      congrArg (fun q : (RedCFM P × P.M) × (Bool × (Bool × Option Bool)) => q.2.1) h2.1
    exact hbc1.symm.trans hbc2
  have hB_pres2 : ∀ x y : A' × (RedCFM P × RedCFB P),
      liftB (redUnitaryB P ⟨P.rounds + 1, by omega⟩) x y ≠ 0 → x.2.2.2.1.2 = y.2.2.2.1.2 := by
    intro ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩ hne
    simp only [liftB_apply, ne_eq, ite_eq_right_iff, not_forall] at hne
    have hUB : redUnitaryB P ⟨P.rounds + 1, by omega⟩ = permUnitary (redPermB2 P) := by
      simp [redUnitaryB_eq]
    have hne' := hne.2
    rw [hUB] at hne'
    simp only [permUnitary_apply, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hne'
    exact (congrArg (fun p : RedCFM P × RedCFB P => p.2.2.1.2) hne').symm
  have htr_eval : ∀ φ : EuclideanSpace ℂ (A' × (RedCFM P × RedCFB P)),
      (P_op * pureState φ).trace.re =
      ∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
        ∑ b_ag : Bool × Option Bool,
        ‖φ.ofLp (a', (m_all, ((b, m_t), ((y, b₀), b_ag))))‖ ^ 2 := by
    intro φ
    rw [Matrix.trace, Fintype.sum_prod_type]
    conv_lhs => arg 1; arg 2; ext a'; rw [Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Complex.re_sum]
    have hinner : ∀ (a₁ : A') (m₁ : RedCFM P) (b₁ : RedCFB P),
        ((P_op * pureState φ) (a₁, m₁, b₁) (a₁, m₁, b₁)).re =
        if b₁.2.1.2 = b₀ then ‖φ.ofLp (a₁, (m₁, b₁))‖ ^ 2 else 0 := by
      intro a₁ m₁ b₁
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      conv_lhs => arg 1; arg 2; ext a₂; rw [Fintype.sum_prod_type]
      simp_rw [hP_entry]
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases hb : b₁.2.1.2 = b₀
            · simp only [hb, and_self, ↓reduceIte, one_mul, pureState_apply, Complex.star_def,
                Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
            · simp [hb]
          · intro z _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m_all _ => ?_
    rw [expand_redCFB_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m_t _ =>
      Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro x _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [← htr_eval ψ_fin]
  dsimp only [ψ_fin]
  rw [hP_pres _ (hliftB_cancel _ (redUnitaryB_mem P _)) (hP_mul _ hB_pres2),
    hP_pres _ (hliftA_cancel _ (huA_S _)) (hP_mul _ (hA_pres _)),
    hP_pres _ (hliftB_cancel _ (redUnitaryB_mem P _)) (hP_mul _ hB_pres1),
    hP_pres _ (hliftA_cancel _ (huA_S _)) (hP_mul _ (hA_pres _)),
    htr_eval ψ_mid]
  have hnormM : ∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, P.initM_norm, one_pow]
  have hexpand_m : ∀ (F : RedCFM P → ℝ),
      (∑ m_all : RedCFM P, F m_all) =
      ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, F ((m, m_b), m_ag) := fun F => by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [hexpand_m]
  have hyb : ∀ a' m m_b m_ag b m_t,
      (∑ y : Bool, ∑ b_ag : Bool × Option Bool,
        ‖ψ_mid.ofLp (a', (((m, m_b), m_ag), ((b, m_t), ((y, b₀), b_ag))))‖ ^ 2) =
      (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 * ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2 := by
    intro a' m m_b m_ag b m_t
    rw [Finset.sum_eq_single false]
    · rw [Finset.sum_eq_single (false, none)]
      · rw [hmid_eq]
        simp only [and_self, ↓reduceIte, norm_mul, mul_pow, norm_plusKet_sq]; ring
      · intro x _ hne; rw [hmid_eq]; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro x _ hne
      refine Finset.sum_eq_zero fun b_ag _ => ?_
      rw [hmid_eq]; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hyb]
  have hreord : (∑ a' : A', ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool,
        ∑ b : P.B, ∑ m_t : P.M,
        (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 * ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2) =
      (1 / 2) * (∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2) * ‖ψ_S0‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hS0_exp : (∑ p : (A' × (Bool × (Bool × Option Bool))) × (P.M × P.B), ‖ψ_S0.ofLp p‖ ^ 2) =
        ∑ a' : A', ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ m_t : P.M, ∑ b : P.B,
          ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m_b _ => Finset.sum_congr rfl fun m_ag _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hS0_exp]
    have h1 : ∀ a' m_b m_ag m_t b,
        (∑ m : P.M, (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 * ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2) =
        (1 / 2) * (∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2) *
          ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2 := by
      intro a' m_b m_ag m_t b; rw [Finset.mul_sum, Finset.sum_mul]
    calc (∑ a' : A', ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool,
            ∑ b : P.B, ∑ m_t : P.M,
            (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 * ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2)
        = ∑ a' : A', ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ m_t : P.M, ∑ b : P.B,
            ∑ m : P.M, (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 *
              ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m_b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m_ag _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = (1 / 2) * (∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2) *
            ∑ a' : A', ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ m_t : P.M, ∑ b : P.B,
              ‖ψ_S0.ofLp ((a', m_b, m_ag), m_t, b)‖ ^ 2 := by
          simp_rw [h1, ← Finset.mul_sum]
  rw [hreord, hnormM, hnormS0]; ring

private theorem redRabinToCF_alice_isometry_prob (P : ROTProtocol) {A' A'' : Type}
    [Fintype A'] [DecidableEq A'] [Fintype A''] [DecidableEq A'']
    (V : Matrix (A' × RedCFM P) A'' ℂ) (hV_iso : Vᴴ * V = 1)
    (guessOf : A' × RedCFM P → Bool)
    (ψ_S0 : EuclideanSpace ℂ (A'' × (P.M × P.B))) (y : Bool) :
    let M_raw : POVM Bool (A' × RedCFM P) := (POVM.basis (ι := A' × RedCFM P)).map guessOf
    let measA₀ : POVM Bool A'' :=
      { effect := fun g => Vᴴ * M_raw.effect g * V
        posSemidef := fun g => (M_raw.posSemidef g).conjTranspose_mul_mul_same V
        sum_effect := by
          rw [← Matrix.sum_mul, ← Matrix.mul_sum, M_raw.sum_effect, Matrix.mul_one, hV_iso] }
    jointProb (M := P.M) measA₀ P.measB ψ_S0 y y =
      ∑ a' : A', ∑ m_all : RedCFM P,
        if guessOf (a', m_all) = y then
          ∑ m_t : P.M, ∑ b : P.B,
            ‖∑ x : A'', ∑ b' : P.B,
              V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                ψ_S0.ofLp (x, m_t, b')‖ ^ 2
        else 0 := by
  intro M_raw measA₀
  rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  conv_lhs =>
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, pureState_apply]
  have hcollapse_m : ∀ x₂ : A'', ∀ m₂ : P.M, ∀ b₂ : P.B, ∀ x₁ : A'',
      (∑ m₁ : P.M, ∑ b₁ : P.B,
        measA₀.effect y x₂ x₁ * ((if m₂ = m₁ then (1 : ℂ) else 0) * P.measB.effect y b₂ b₁) *
        (ψ_S0.ofLp (x₁, m₁, b₁) * star (ψ_S0.ofLp (x₂, m₂, b₂)))) =
      ∑ b₁ : P.B, measA₀.effect y x₂ x₁ * P.measB.effect y b₂ b₁ *
        (ψ_S0.ofLp (x₁, m₂, b₁) * star (ψ_S0.ofLp (x₂, m₂, b₂))) := by
    intro x₂ m₂ b₂ x₁
    rw [Finset.sum_eq_single m₂]
    · refine Finset.sum_congr rfl fun b₁ _ => by simp
    · intro m₁ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hM : ∀ x₂ x₁ : A'', measA₀.effect y x₂ x₁ =
      ∑ r : A' × RedCFM P, if guessOf r = y then star (V r x₂) * V r x₁ else 0 := by
    intro x₂ x₁
    simp only [measA₀, Matrix.mul_apply, conjTranspose_apply, M_raw, povm_basis_map_effect]
    have h1 : ∀ r : A' × RedCFM P,
        (∑ r' : A' × RedCFM P, star (V r' x₂) *
          (if r' = r ∧ guessOf r' = y then (1 : ℂ) else 0)) * V r x₁ =
        if guessOf r = y then star (V r x₂) * V r x₁ else 0 := by
      intro r
      rw [Finset.sum_eq_single r]
      · by_cases hg : guessOf r = y <;> simp [hg]
      · intro r' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h1]
  have hrhs : ∀ r : A' × RedCFM P, ∀ m_t : P.M,
      (∑ b : P.B, ‖∑ x : A'', ∑ b' : P.B,
        V r x * povmDilationUnitary P.measB false (b, y) (b', false) *
          ψ_S0.ofLp (x, m_t, b')‖ ^ 2) =
      (∑ x₂ : A'', ∑ b₂ : P.B, ∑ x₁ : A'', ∑ b₁ : P.B,
        (star (V r x₂) * V r x₁) * P.measB.effect y b₂ b₁ *
          (ψ_S0.ofLp (x₁, m_t, b₁) * star (ψ_S0.ofLp (x₂, m_t, b₂)))).re := by
    intro r m_t
    have hrew : ∀ b : P.B,
        (∑ x : A'', ∑ b' : P.B,
          V r x * povmDilationUnitary P.measB false (b, y) (b', false) *
            ψ_S0.ofLp (x, m_t, b')) =
        ∑ b' : P.B, povmDilationUnitary P.measB false (b, y) (b', false) *
          (∑ x : A'', V r x * ψ_S0.ofLp (x, m_t, b')) := by
      intro b; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
    simp_rw [hrew, sum_povmDilation_norm_sq]
    congr 1
    simp_rw [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    have hswap4 : ∀ {X : Type} [Fintype X] (F : P.B → P.B → X → X → ℂ),
        (∑ b₁, ∑ b₂, ∑ x₁, ∑ x₂, F b₁ b₂ x₁ x₂) =
        ∑ x₂, ∑ b₂, ∑ x₁, ∑ b₁, F b₁ b₂ x₁ x₂ := by
      intro X _ F
      let e : (P.B × P.B × X × X) ≃ (X × P.B × X × P.B) :=
        { toFun := fun ⟨b₁, b₂, x₁, x₂⟩ => ⟨x₂, b₂, x₁, b₁⟩
          invFun := fun ⟨x₂, b₂, x₁, b₁⟩ => ⟨b₁, b₂, x₁, x₂⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
        e.sum_comp (fun q => F q.2.2.2 q.2.1 q.2.2.1 q.1)
    rw [hswap4 (X := A'')]
    refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun b₂ _ =>
      Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun b₁ _ => by ring
  conv_rhs => rw [← Fintype.sum_prod_type']
  have hstep : ∀ r : A' × RedCFM P,
      (if guessOf r = y then
        ∑ m_t : P.M, ∑ b : P.B,
          ‖∑ x : A'', ∑ b' : P.B,
            V r x * povmDilationUnitary P.measB false (b, y) (b', false) *
              ψ_S0.ofLp (x, m_t, b')‖ ^ 2
       else 0) =
      (∑ m_t : P.M, ∑ x₂ : A'', ∑ b₂ : P.B, ∑ x₁ : A'', ∑ b₁ : P.B,
        (if guessOf r = y then star (V r x₂) * V r x₁ else 0) * P.measB.effect y b₂ b₁ *
          (ψ_S0.ofLp (x₁, m_t, b₁) * star (ψ_S0.ofLp (x₂, m_t, b₂)))).re := by
    intro r
    by_cases hg : guessOf r = y
    · simp only [hg, ↓reduceIte]
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun m_t _ => hrhs r m_t
    · simp [hg]
  simp_rw [hstep, ← Complex.re_sum]
  congr 1
  conv_lhs =>
    arg 2; ext x₂; arg 2; ext m₂; arg 2; ext b₂; arg 2; ext x₁
    rw [hcollapse_m x₂ m₂ b₂ x₁]
  simp_rw [hM]
  have hpull : ∀ x₂ : A'', ∀ m₂ : P.M, ∀ b₂ : P.B, ∀ x₁ : A'', ∀ b₁ : P.B,
      (∑ r : A' × RedCFM P, if guessOf r = y then star (V r x₂) * V r x₁ else 0) *
        P.measB.effect y b₂ b₁ *
        (ψ_S0.ofLp (x₁, m₂, b₁) * star (ψ_S0.ofLp (x₂, m₂, b₂))) =
      ∑ r : A' × RedCFM P,
        (if guessOf r = y then star (V r x₂) * V r x₁ else 0) * P.measB.effect y b₂ b₁ *
          (ψ_S0.ofLp (x₁, m₂, b₁) * star (ψ_S0.ofLp (x₂, m₂, b₂))) := by
    intro _ _ _ _ _; rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [hpull]
  have hswap6 : ∀ {X R : Type} [Fintype X] [Fintype R]
      (F : X → P.M → P.B → X → P.B → R → ℂ),
      (∑ x₂, ∑ m₂, ∑ b₂, ∑ x₁, ∑ b₁, ∑ r, F x₂ m₂ b₂ x₁ b₁ r) =
      ∑ r, ∑ m₂, ∑ x₂, ∑ b₂, ∑ x₁, ∑ b₁, F x₂ m₂ b₂ x₁ b₁ r := by
    intro X R _ _ F
    let e : (X × P.M × P.B × X × P.B × R) ≃ (R × P.M × X × P.B × X × P.B) :=
      { toFun := fun ⟨x₂, m₂, b₂, x₁, b₁, r⟩ => ⟨r, m₂, x₂, b₂, x₁, b₁⟩
        invFun := fun ⟨r, m₂, x₂, b₂, x₁, b₁⟩ => ⟨x₂, m₂, b₂, x₁, b₁, r⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
      e.sum_comp (fun q => F q.2.2.1 q.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 q.1)
  exact hswap6 (X := A'') (R := A' × RedCFM P) _

/-! ### Upper Bound: `P_{A,0} ≤ 1/2 + (1/2) P_A^*` -/

private theorem redRabinToCF_aliceCheatingProb_le (P : ROTProtocol) :
    cfAliceCheatingProb (redRabinToCF P) false ≤ 1 / 2 + (1 / 2) * rotAliceCheatingProb P := by
  refine cfAliceCheatingProb_le fun S => ?_
  let A' := Fin (S.ancDim + 1)
  let M_ext := Bool × (Bool × Option Bool)
  let A'' := A' × M_ext
  let uA_S : Fin (P.rounds + 2) → Matrix (A' × RedCFM P) (A' × RedCFM P) ℂ := S.unitaryA
  have huA_S_mem : ∀ k, uA_S k ∈ unitaryGroup (A' × RedCFM P) ℂ := S.unitaryA_mem
  let eAM : (A' × RedCFM P) ≃ (A'' × P.M) :=
    { toFun := fun ⟨a', ⟨m, m_b⟩, m_ag⟩ => ⟨⟨a', m_b, m_ag⟩, m⟩
      invFun := fun ⟨⟨a', m_b, m_ag⟩, m⟩ => ⟨a', ⟨m, m_b⟩, m_ag⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let initA₀ : EuclideanSpace ℂ A'' := prodState S.initA (basisKet (false, (false, none)))
  have hinitA₀_norm : ‖initA₀‖ = 1 := by
    rw [norm_prodState, S.initA_norm, norm_basisKet, mul_one]
  let uA₀ : Fin P.rounds → Matrix (A'' × P.M) (A'' × P.M) ℂ := fun k =>
    (uA_S ⟨k.1, by omega⟩).reindex eAM eAM
  have huA₀_mem : ∀ k, uA₀ k ∈ unitaryGroup (A'' × P.M) ℂ := fun k => by
    rw [Matrix.mem_unitaryGroup_iff']
    have hU := Matrix.mem_unitaryGroup_iff'.mp (huA_S_mem ⟨k.1, by omega⟩)
    ext x y
    simp only [uA₀, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      reindex_apply, submatrix_apply, Matrix.one_apply]
    rw [eAM.symm.sum_comp (fun z => star (uA_S ⟨k.1, by omega⟩ z (eAM.symm x)) *
      uA_S ⟨k.1, by omega⟩ z (eAM.symm y))]
    have h := congrFun (congrFun hU (eAM.symm x)) (eAM.symm y)
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simpa [eAM.symm.injective.eq_iff] using h
  let U_post : Matrix (A' × RedCFM P) (A' × RedCFM P) ℂ :=
    uA_S ⟨P.rounds + 1, by omega⟩ * uA_S ⟨P.rounds, by omega⟩
  have hU_post_mem : U_post ∈ unitaryGroup (A' × RedCFM P) ℂ :=
    mul_mem (huA_S_mem _) (huA_S_mem _)
  let V : Matrix (A' × RedCFM P) A'' ℂ :=
    Matrix.of fun row col =>
      ∑ m : P.M, U_post row (col.1, ((m, col.2.1), col.2.2)) * P.initM.ofLp m
  have hV_iso : Vᴴ * V = 1 := by
    ext x y
    have hU := Matrix.mem_unitaryGroup_iff'.mp hU_post_mem
    simp only [Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply, star_sum, star_mul,
      Finset.sum_mul, Finset.mul_sum, Matrix.one_apply]
    have hreord : (∑ r : A' × RedCFM P, ∑ m₂ : P.M, ∑ m₁ : P.M,
        star (P.initM.ofLp m₁) * star (U_post r (x.1, ((m₁, x.2.1), x.2.2))) *
          (U_post r (y.1, ((m₂, y.2.1), y.2.2)) * P.initM.ofLp m₂)) =
        ∑ m₁ : P.M, ∑ m₂ : P.M,
          (∑ r : A' × RedCFM P,
            star (U_post r (x.1, ((m₁, x.2.1), x.2.2))) *
              U_post r (y.1, ((m₂, y.2.1), y.2.2))) *
            (star (P.initM.ofLp m₁) * P.initM.ofLp m₂) := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext m₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hreord]
    have hent : ∀ m₁ m₂ : P.M,
        (∑ r : A' × RedCFM P,
          star (U_post r (x.1, ((m₁, x.2.1), x.2.2))) * U_post r (y.1, ((m₂, y.2.1), y.2.2))) =
        if (x.1, ((m₁, x.2.1), x.2.2)) = (y.1, ((m₂, y.2.1), y.2.2)) then 1 else 0 := by
      intro m₁ m₂
      have h := congrFun (congrFun hU (x.1, ((m₁, x.2.1), x.2.2))) (y.1, ((m₂, y.2.1), y.2.2))
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
        Matrix.one_apply] using h
    simp_rw [hent]
    by_cases hxy : x = y
    · subst hxy
      simp only [Prod.mk.injEq, true_and, and_true, ↓reduceIte]
      have h1 : ∀ m₁ : P.M,
          (∑ m₂ : P.M, (if m₁ = m₂ then (1 : ℂ) else 0) *
            (star (P.initM.ofLp m₁) * P.initM.ofLp m₂)) =
          star (P.initM.ofLp m₁) * P.initM.ofLp m₁ := fun m₁ => by
        rw [Finset.sum_eq_single m₁]
        · simp
        · intro m₂ _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [h1]
      have h2 : ∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, P.initM_norm, one_pow]
      have hterm : ∀ m : P.M,
          star (P.initM.ofLp m) * P.initM.ofLp m = ((‖P.initM.ofLp m‖ ^ 2 : ℝ) : ℂ) := fun m => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Complex.ofReal_sum, h2, Complex.ofReal_one]
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
      have hne : (x.1, ((m₁, x.2.1), x.2.2)) ≠ (y.1, ((m₂, y.2.1), y.2.2)) := fun h => by
        apply hxy
        exact Prod.ext (Prod.mk.inj h).1
          (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2
            (Prod.mk.inj (Prod.mk.inj h).2).2)
      simp [hne]
  let guessOf : A' × RedCFM P → Bool := fun p =>
    match p.2.2 with
    | (false, some true) => true
    | _ => false
  let M_raw : POVM Bool (A' × RedCFM P) := (POVM.basis (ι := A' × RedCFM P)).map guessOf
  let measA₀ : POVM Bool A'' :=
    { effect := fun g => Vᴴ * M_raw.effect g * V
      posSemidef := fun g => (M_raw.posSemidef g).conjTranspose_mul_mul_same V
      sum_effect := by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, M_raw.sum_effect, Matrix.mul_one, hV_iso] }
  let S₀ : CheatingAlice P Bool :=
    CheatingAlice.ofFintype P A'' initA₀ hinitA₀_norm uA₀ huA₀_mem measA₀
  let ψ_S0 := runRounds P.rounds uA₀ P.unitaryB (prodState initA₀ (prodState P.initM P.initB))
  have hnormS0 : ‖ψ_S0‖ ^ 2 = 1 := by
    have h := norm_runRounds P.rounds uA₀ P.unitaryB huA₀_mem P.unitaryB_mem
      (prodState initA₀ (prodState P.initM P.initB))
    rw [norm_prodState, hinitA₀_norm, norm_prodState, P.initM_norm, P.initB_norm,
      mul_one, mul_one] at h
    rw [h, one_pow]
  let ψ_init : EuclideanSpace ℂ (A' × (RedCFM P × RedCFB P)) :=
    prodState S.initA (prodState (redInitM P) (redInitB P))
  have hrunP : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      ∀ (a' : A') (m : P.M) (m_b : Bool) (m_ag : Bool × Option Bool)
        (b : P.B) (m_t : P.M) (y b_c : Bool) (b_ag : Bool × Option Bool),
        (runRounds k (fun i => uA_S ⟨i.1, by omega⟩) (fun i => redUnitaryB P ⟨i.1, by omega⟩)
          ψ_init).ofLp (a', (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
        (if k = P.rounds ∧ 0 < P.rounds then
          (runRounds k (fun i => uA₀ ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
            (prodState initA₀ (prodState P.initM P.initB))).ofLp
              ((a', m_b, m_ag), m_t, b) * P.initM.ofLp m
         else
          (runRounds k (fun i => uA₀ ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
            (prodState initA₀ (prodState P.initM P.initB))).ofLp
              ((a', m_b, m_ag), m, b) * P.initM.ofLp m_t) *
          (if y = false ∧ b_ag = (false, none) then plusKet.ofLp b_c else 0) := by
    intro k
    induction k with
    | zero =>
      intro _ a' m m_b m_ag b m_t y b_c b_ag
      rw [runRounds_zero, runRounds_zero]
      have h0f : ¬ (0 = P.rounds ∧ 0 < P.rounds) := by omega
      simp only [h0f, ↓reduceIte, ψ_init, redInitM, redInitB, initA₀, prodState_apply,
        basisKet_apply,
        M_ext]
      cases m_b <;> cases y <;> by_cases hmag : m_ag = (false, none) <;>
        by_cases hbag : b_ag = (false, none) <;> simp [hmag, hbag]
      ring
    | succ k ih =>
      intro hk a' m m_b m_ag b m_t y b_c b_ag
      have hklt : k < P.rounds := hk
      have hne : ¬ (k = P.rounds ∧ 0 < P.rounds) := by omega
      have hprev := ih (Nat.le_of_succ_le hk)
      simp only [hne, ↓reduceIte] at hprev
      rw [runRounds_succ, runRounds_succ]
      simp only [Fin.val_last, Fin.val_castSucc]
      have hstepA : ∀ (a₁ : A') (m₁ : P.M) (m_b₁ : Bool) (m_ag₁ : Bool × Option Bool)
          (b₁ : P.B) (m_t₁ : P.M),
          (applyMat (liftA (uA_S ⟨k, by omega⟩))
            (runRounds k (fun i => uA_S ⟨i.1, by omega⟩)
              (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init)).ofLp
              (a₁, (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y, b_c), b_ag)))) =
          (applyMat (liftA (uA₀ ⟨k, hklt⟩))
            (runRounds k (fun i => uA₀ ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
              (prodState initA₀ (prodState P.initM P.initB)))).ofLp
              ((a₁, m_b₁, m_ag₁), m₁, b₁) * P.initM.ofLp m_t₁ *
            (if y = false ∧ b_ag = (false, none) then plusKet.ofLp b_c else 0) := by
        intro a₁ m₁ m_b₁ m_ag₁ b₁ m_t₁
        rw [applyMat_liftA_apply, applyMat_liftA_apply]
        have hLHS : (∑ a'' : A', ∑ m_all'' : RedCFM P,
              uA_S ⟨k, by omega⟩ (a₁, ((m₁, m_b₁), m_ag₁)) (a'', m_all'') *
              (runRounds k (fun i => uA_S ⟨i.1, by omega⟩)
                (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init).ofLp
                  (a'', (m_all'', ((b₁, m_t₁), ((y, b_c), b_ag))))) =
            ∑ x : A'', ∑ m'' : P.M,
              uA₀ ⟨k, hklt⟩ ((a₁, m_b₁, m_ag₁), m₁) (x, m'') *
              ((runRounds k (fun i => uA₀ ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
                (prodState initA₀ (prodState P.initM P.initB))).ofLp (x, m'', b₁) *
                P.initM.ofLp m_t₁ *
                (if y = false ∧ b_ag = (false, none) then plusKet.ofLp b_c else 0)) := by
          conv_lhs => rw [← Fintype.sum_prod_type', ← eAM.symm.sum_comp]
          conv_rhs => rw [← Fintype.sum_prod_type']
          refine Finset.sum_congr rfl fun p _ => ?_
          rcases p with ⟨⟨a'', m_b'', m_ag''⟩, m''⟩
          dsimp only [eAM, Equiv.coe_fn_symm_mk]
          rw [hprev]; rfl
        rw [hLHS, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m'' _ => by ring
      have hstepB_inner : ∀ (m₁ m_t₁ : P.M),
          (applyMat (liftB (embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩)))
            (applyMat (liftA (uA_S ⟨k, by omega⟩))
              (runRounds k (fun i => uA_S ⟨i.1, by omega⟩)
                (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init))).ofLp
              (a', (((m₁, m_b), m_ag), ((b, m_t₁), ((y, b_c), b_ag)))) =
          (applyMat (liftB (P.unitaryB ⟨k, hklt⟩))
            (applyMat (liftA (uA₀ ⟨k, hklt⟩))
              (runRounds k (fun i => uA₀ ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
                (prodState initA₀ (prodState P.initM P.initB))))).ofLp
              ((a', m_b, m_ag), m₁, b) * P.initM.ofLp m_t₁ *
            (if y = false ∧ b_ag = (false, none) then plusKet.ofLp b_c else 0) := by
        intro m₁ m_t₁
        rw [applyMat_liftB_embedUnitary, applyMat_liftB_apply]
        simp only [redEquivMB_apply, redEquivMB_symm_apply,
          Fintype.sum_prod_type]
        simp_rw [hstepA]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m'' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b'' _ => by ring
      by_cases hlast : k + 1 = P.rounds
      · have hpos : 0 < P.rounds := by omega
        simp only [hlast, hpos, and_self, ↓reduceIte]
        have hUB : redUnitaryB P ⟨k, by omega⟩ =
            permUnitary (redPermSwapM P) *
              embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩) := by
          simp only [redUnitaryB_eq, hklt, hlast, ↓reduceDIte, ↓reduceIte]
        rw [hUB, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
        exact hstepB_inner m_t m
      · have hne' : ¬ (k + 1 = P.rounds ∧ 0 < P.rounds) := fun h => hlast h.1
        simp only [hne', ↓reduceIte]
        have hUB : redUnitaryB P ⟨k, by omega⟩ =
            embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩) := by
          simp only [redUnitaryB_eq, hklt, hlast, ↓reduceDIte, ↓reduceIte]
        rw [hUB]
        exact hstepB_inner m m_t
  let ψ_mid := runRounds P.rounds
    (fun i => uA_S ⟨i.1, by omega⟩) (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init
  have hmid_eq : ∀ (a' : A') (m : P.M) (m_b : Bool) (m_ag : Bool × Option Bool)
      (b : P.B) (m_t : P.M) (y b_c : Bool) (b_ag : Bool × Option Bool),
      ψ_mid.ofLp (a', (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
      ψ_S0.ofLp ((a', m_b, m_ag), m_t, b) * P.initM.ofLp m *
        (if y = false ∧ b_ag = (false, none) then plusKet.ofLp b_c else 0) := by
    intro a' m m_b m_ag b m_t y b_c b_ag
    have h0 := hrunP P.rounds le_rfl a' m m_b m_ag b m_t y b_c b_ag
    by_cases hpos : 0 < P.rounds
    · simpa [ψ_mid, ψ_S0, hpos] using h0
    · have hR0 : P.rounds = 0 := Nat.eq_zero_of_not_pos hpos
      simp only [hpos, and_false, ↓reduceIte] at h0
      have hst : ψ_S0 = prodState initA₀ (prodState P.initM P.initB) := by
        dsimp only [ψ_S0]; rw [runRounds_cast hR0, runRounds_zero]
      have hst' : runRounds P.rounds (fun i => uA₀ ⟨i.1, by omega⟩)
          (fun i => P.unitaryB ⟨i.1, by omega⟩)
          (prodState initA₀ (prodState P.initM P.initB)) = ψ_S0 := rfl
      rw [hst', hst] at h0
      rw [h0, hst]
      simp only [prodState_apply]; ring
  let ψ_fin : EuclideanSpace ℂ (A' × (RedCFM P × RedCFB P)) :=
    runRounds (P.rounds + 2) uA_S (redUnitaryB P) ψ_init
  have hfin_eq : ψ_fin =
      applyMat (liftB (redUnitaryB P ⟨P.rounds + 1, by omega⟩))
        (applyMat (liftA (uA_S ⟨P.rounds + 1, by omega⟩))
          (applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
            (applyMat (liftA (uA_S ⟨P.rounds, by omega⟩)) ψ_mid))) := by
    dsimp only [ψ_fin, ψ_mid]
    rw [runRounds_succ, runRounds_succ]; rfl
  have hmarg : (redRabinToCF P).aliceCheatBobMarg S (some false) =
      ∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool,
        ∑ b_ag : Bool × Option Bool,
        if redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some false then
          ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
        else 0 := by
    rw [(redRabinToCF P).aliceCheatBobMarg_eq]
    have hstep : (∑ a : Unit, (redRabinToCF P).aliceCheatProb S a (some false)) =
        jointProb (M := RedCFM P) ((POVM.basis (ι := A')).map fun _ => ())
          ((POVM.basis (ι := RedCFB P)).map redCFBobOut) ψ_fin () (some false) := by
      simp_rw [(redRabinToCF P).aliceCheatProb_eq]
      have hstate : (redRabinToCF P).aliceCheatState S = ψ_fin := by
        rw [(redRabinToCF P).aliceCheatState_eq]; rfl
      have h1 := sum_jointProb_left (M := RedCFM P) S.measA
        ((POVM.basis (ι := RedCFB P)).map redCFBobOut) ψ_fin (some false)
      have h2 := sum_jointProb_left (M := RedCFM P) (POVM.const () : POVM Unit A')
        ((POVM.basis (ι := RedCFB P)).map redCFBobOut) ψ_fin (some false)
      rw [Fintype.sum_unique] at h2
      have hLHS_eq : (∑ a : Unit, jointProb (M := (redRabinToCF P).M) S.measA
            (redRabinToCF P).measB ((redRabinToCF P).aliceCheatState S) a (some false)) =
          ∑ a : Unit, jointProb (M := RedCFM P) S.measA
            ((POVM.basis (ι := RedCFB P)).map redCFBobOut) ψ_fin a (some false) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hstate]; rfl
      rw [hLHS_eq, h1, ← h2, povm_const_eq_basis_map]
    rw [hstep, jointProb_basis_map, expand_redCF_sum]
    simp only [true_and]
  have hsplit : (redRabinToCF P).aliceCheatBobMarg S (some false) =
      (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
        ∑ b_ag : Bool × Option Bool,
        if redCFBobOut (P := P) ((b, m_t), ((y, false), b_ag)) = some false then
          ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, false), b_ag))))‖ ^ 2 else 0) +
      (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
        ∑ b_ag : Bool × Option Bool,
        if redCFBobOut (P := P) ((b, m_t), ((y, true), b_ag)) = some false then
          ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, true), b_ag))))‖ ^ 2 else 0) := by
    rw [hmarg]
    have hsumB : ∀ a' m_all b m_t y,
        (∑ b_c : Bool, ∑ b_ag : Bool × Option Bool,
          if redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some false then
            ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2 else 0) =
        (∑ b_ag : Bool × Option Bool,
          if redCFBobOut (P := P) ((b, m_t), ((y, false), b_ag)) = some false then
            ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, false), b_ag))))‖ ^ 2 else 0) +
        (∑ b_ag : Bool × Option Bool,
          if redCFBobOut (P := P) ((b, m_t), ((y, true), b_ag)) = some false then
            ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, true), b_ag))))‖ ^ 2 else 0) := by
      intro _ _ _ _ _
      rw [Fintype.sum_bool, add_comm]
    simp_rw [hsumB, Finset.sum_add_distrib]
  have hnorm_true :
      (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
        ∑ b_ag : Bool × Option Bool,
        ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, true), b_ag))))‖ ^ 2) = 1 / 2 := by
    rw [hfin_eq]
    exact redRabinToCF_alice_branch_norm P uA_S huA_S_mem ψ_mid ψ_S0 hnormS0 hmid_eq true
  have htrue_le : (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
      ∑ b_ag : Bool × Option Bool,
      if redCFBobOut (P := P) ((b, m_t), ((y, true), b_ag)) = some false then
        ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, true), b_ag))))‖ ^ 2 else 0) ≤ 1 / 2 := by
    rw [← hnorm_true]
    refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun m_all _ =>
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun m_t _ =>
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b_ag _ => ?_
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hfalse_val : ∀ (a' : A') (m_all : RedCFM P) (b : P.B) (m_t : P.M) (y : Bool)
      (b_ag : Bool × Option Bool),
      ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, false), b_ag)))) =
      if b_ag = m_all.2 then
        plusKet.ofLp false *
          ∑ x : A'', ∑ b' : P.B,
            V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
              ψ_S0.ofLp (x, m_t, b')
      else 0 := by
    intro a' m_all b m_t y b_ag
    have hUB2 : redUnitaryB P ⟨P.rounds + 1, by omega⟩ = permUnitary (redPermB2 P) := by
      simp [redUnitaryB_eq]
    have hUB1 : redUnitaryB P ⟨P.rounds, by omega⟩ =
        permUnitary (redPermBCoin P) *
          embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false) := by
      simp [redUnitaryB_eq]
    rw [hfin_eq, hUB2, applyMat_liftB_permUnitary_apply]
    have hs2 : (redPermB2 P).symm (m_all, ((b, m_t), ((y, false), b_ag))) =
        (m_all, ((b, m_t), ((y, false), pairPerm m_all.2 b_ag))) := rfl
    rw [hs2]
    have hstep_post : ∀ (b₁ : P.B) (y₁ : Bool) (b_ag₁ : Bool × Option Bool),
        (applyMat (liftA (uA_S ⟨P.rounds + 1, by omega⟩))
          (applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
            (applyMat (liftA (uA_S ⟨P.rounds, by omega⟩)) ψ_mid))).ofLp
            (a', (m_all, ((b₁, m_t), ((y₁, false), b_ag₁)))) =
        if b_ag₁ = (false, none) then
          plusKet.ofLp false *
            ∑ x : A'', ∑ b' : P.B,
              V (a', m_all) x * povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                ψ_S0.ofLp (x, m_t, b')
        else 0 := by
      intro b₁ y₁ b_ag₁
      have hmid1 : ∀ (a₁ : A') (m₁ : RedCFM P),
          (applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
            (applyMat (liftA (uA_S ⟨P.rounds, by omega⟩)) ψ_mid)).ofLp
              (a₁, (m₁, ((b₁, m_t), ((y₁, false), b_ag₁)))) =
          if b_ag₁ = (false, none) then
            plusKet.ofLp false *
              ∑ x : A'', ∑ m'' : P.M, ∑ b' : P.B,
                uA_S ⟨P.rounds, by omega⟩ (a₁, m₁) (x.1, ((m'', x.2.1), x.2.2)) *
                  P.initM.ofLp m'' * povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                  ψ_S0.ofLp (x, m_t, b')
          else 0 := by
        intro a₁ m₁
        rw [hUB1, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
        have hs1 : (redPermBCoin P).symm (m₁, ((b₁, m_t), ((y₁, false), b_ag₁))) =
            (m₁, ((b₁, m_t), ((y₁, false), b_ag₁))) := by
          rcases m₁ with ⟨⟨mP, m_b⟩, m_ag⟩
          change (((mP, xor m_b false), m_ag), ((b₁, m_t), ((y₁, false), b_ag₁))) = _
          simp
        rw [hs1, applyMat_liftB_embedUnitary]
        simp only [redEquivBDil_apply, redEquivBDil_symm_apply,
          Fintype.sum_prod_type]
        have hA1 : ∀ b' : P.B, ∀ y' : Bool,
            (applyMat (liftA (uA_S ⟨P.rounds, by omega⟩)) ψ_mid).ofLp
              (a₁, (m₁, ((b', m_t), ((y', false), b_ag₁)))) =
            if y' = false ∧ b_ag₁ = (false, none) then
              plusKet.ofLp false *
                ∑ x : A'', ∑ m'' : P.M,
                  uA_S ⟨P.rounds, by omega⟩ (a₁, m₁) (x.1, ((m'', x.2.1), x.2.2)) *
                    P.initM.ofLp m'' * ψ_S0.ofLp (x, m_t, b')
            else 0 := by
          intro b' y'
          rw [applyMat_liftA_apply, ← Fintype.sum_prod_type', ← eAM.symm.sum_comp,
            Fintype.sum_prod_type]
          by_cases hy : y' = false ∧ b_ag₁ = (false, none)
          · conv_rhs => simp only [hy, ↓reduceIte]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m'' _ => ?_
            rcases x with ⟨a'', m_b'', m_ag''⟩
            dsimp only [eAM, Equiv.coe_fn_symm_mk]
            rw [hmid_eq]
            simp only [hy, and_self, ↓reduceIte]; ring
          · conv_rhs => simp only [hy, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun m'' _ => ?_
            rcases x with ⟨a'', m_b'', m_ag''⟩
            dsimp only [eAM, Equiv.coe_fn_symm_mk]
            rw [hmid_eq]
            simp only [hy, ↓reduceIte, mul_zero]
        simp_rw [hA1]
        by_cases hbag : b_ag₁ = (false, none)
        · conv_rhs => simp only [hbag, ↓reduceIte]
          have hy : ∀ b' : P.B,
              (∑ y' : Bool, povmDilationUnitary P.measB false (b₁, y₁) (b', y') *
                if y' = false ∧ b_ag₁ = (false, none) then
                  plusKet.ofLp false *
                    ∑ x : A'', ∑ m'' : P.M,
                      uA_S ⟨P.rounds, by omega⟩ (a₁, m₁) (x.1, ((m'', x.2.1), x.2.2)) *
                        P.initM.ofLp m'' * ψ_S0.ofLp (x, m_t, b')
                else 0) =
              plusKet.ofLp false *
                ∑ x : A'', ∑ m'' : P.M,
                  uA_S ⟨P.rounds, by omega⟩ (a₁, m₁) (x.1, ((m'', x.2.1), x.2.2)) *
                    P.initM.ofLp m'' * povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                    ψ_S0.ofLp (x, m_t, b') := by
            intro b'
            rw [Finset.sum_eq_single false]
            · simp only [hbag, and_self, ↓reduceIte, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m'' _ => by ring
            · intro x _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          simp_rw [hy, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
        · conv_rhs => simp only [hbag, ↓reduceIte]
          refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y' _ => ?_
          have hfalse : ¬ (y' = false ∧ b_ag₁ = (false, none)) := fun h => hbag h.2
          simp only [hfalse, ↓reduceIte, mul_zero]
      rw [applyMat_liftA_apply]
      simp_rw [hmid1]
      by_cases hbag : b_ag₁ = (false, none)
      · simp only [hbag, ↓reduceIte]
        have hfact : ∀ a₁ m₁,
            uA_S ⟨P.rounds + 1, by omega⟩ (a', m_all) (a₁, m₁) *
              (plusKet.ofLp false *
                ∑ x : A'', ∑ m'' : P.M, ∑ b' : P.B,
                  uA_S ⟨P.rounds, by omega⟩ (a₁, m₁) (x.1, ((m'', x.2.1), x.2.2)) *
                    P.initM.ofLp m'' * povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                    ψ_S0.ofLp (x, m_t, b')) =
            plusKet.ofLp false *
              ∑ x : A'', ∑ b' : P.B, ∑ m'' : P.M,
                (uA_S ⟨P.rounds + 1, by omega⟩ (a', m_all) (a₁, m₁) *
                  uA_S ⟨P.rounds, by omega⟩ (a₁, m₁) (x.1, ((m'', x.2.1), x.2.2))) *
                  P.initM.ofLp m'' * povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                  ψ_S0.ofLp (x, m_t, b') := by
          intro a₁ m₁
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun m'' _ => by ring
        simp_rw [hfact, ← Finset.mul_sum]
        congr 1
        rw [← Fintype.sum_prod_type', Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.sum_comm]
        simp only [V, Matrix.of_apply, U_post, Matrix.mul_apply, Finset.sum_mul]
      · simp [hbag]
    rw [hstep_post]
    exact ite_congr (propext (pairPerm_eq_default_iff m_all.2 b_ag)) (fun _ => rfl) (fun _ => rfl)
  have hfalse_le : (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
      ∑ b_ag : Bool × Option Bool,
      if redCFBobOut (P := P) ((b, m_t), ((y, false), b_ag)) = some false then
        ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, false), b_ag))))‖ ^ 2 else 0) ≤
      (1 / 2) * rotAliceSuccessProb P S₀ := by
    have hLHS : (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
        ∑ b_ag : Bool × Option Bool,
        if redCFBobOut (P := P) ((b, m_t), ((y, false), b_ag)) = some false then
          ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, false), b_ag))))‖ ^ 2 else 0) =
        (1 / 2) * ∑ y : Bool, ∑ a' : A', ∑ m_all : RedCFM P,
          if m_all.2 = (false, some y) then
            ∑ m_t : P.M, ∑ b : P.B,
              ‖∑ x : A'', ∑ b' : P.B,
                V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                  ψ_S0.ofLp (x, m_t, b')‖ ^ 2
          else 0 := by
      have hbag : ∀ a' m_all b m_t y,
          (∑ b_ag : Bool × Option Bool,
            if redCFBobOut (P := P) ((b, m_t), ((y, false), b_ag)) = some false then
              ‖ψ_fin.ofLp (a', (m_all, ((b, m_t), ((y, false), b_ag))))‖ ^ 2 else 0) =
          if m_all.2 = (false, some y) then
            (1 / 2) * ‖∑ x : A'', ∑ b' : P.B,
              V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                ψ_S0.ofLp (x, m_t, b')‖ ^ 2
          else 0 := by
        intro a' m_all b m_t y
        rw [Finset.sum_eq_single m_all.2]
        · rw [hfalse_val, redCFBobOut_eq_val]
          simp only [redCFBobOut_false_iff]
          by_cases hm : m_all.2 = (false, some y)
          · simp only [hm, ↓reduceIte, norm_mul, mul_pow, norm_plusKet_sq]
          · simp [hm]
        · intro b_ag _ hne; rw [hfalse_val]; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hbag]
      rw [Finset.mul_sum]
      calc (∑ a' : A', ∑ m_all : RedCFM P, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool,
              if m_all.2 = (false, some y) then
                (1 / 2) * ‖∑ x : A'', ∑ b' : P.B,
                  V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                    ψ_S0.ofLp (x, m_t, b')‖ ^ 2
              else 0)
          = ∑ y : Bool, ∑ a' : A', ∑ m_all : RedCFM P, ∑ m_t : P.M, ∑ b : P.B,
              if m_all.2 = (false, some y) then
                (1 / 2) * ‖∑ x : A'', ∑ b' : P.B,
                  V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                    ψ_S0.ofLp (x, m_t, b')‖ ^ 2
              else 0 := by
            have hswap : ∀ {M' : Type} [Fintype M']
                (F : A' → M' → P.B → P.M → Bool → ℝ),
                (∑ a', ∑ m_all, ∑ b, ∑ m_t, ∑ y, F a' m_all b m_t y) =
                ∑ y, ∑ a', ∑ m_all, ∑ m_t, ∑ b, F a' m_all b m_t y := by
              intro M' _ F
              let e : (A' × M' × P.B × P.M × Bool) ≃ (Bool × A' × M' × P.M × P.B) :=
                { toFun := fun ⟨a', m_all, b, m_t, y⟩ => ⟨y, a', m_all, m_t, b⟩
                  invFun := fun ⟨y, a', m_all, m_t, b⟩ => ⟨a', m_all, b, m_t, y⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
                e.sum_comp (fun q => F q.2.1 q.2.2.1 q.2.2.2.2 q.2.2.2.1 q.1)
            exact hswap (M' := RedCFM P) _
        _ = ∑ y : Bool, (1 / 2) * ∑ a' : A', ∑ m_all : RedCFM P,
              if m_all.2 = (false, some y) then
                ∑ m_t : P.M, ∑ b : P.B,
                  ‖∑ x : A'', ∑ b' : P.B,
                    V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                      ψ_S0.ofLp (x, m_t, b')‖ ^ 2
              else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m_all _ => ?_
            by_cases hm : m_all.2 = (false, some y)
            · simp only [hm, ↓reduceIte, Finset.mul_sum]
            · simp [hm]
    have hy_le : ∀ y : Bool,
        (∑ a' : A', ∑ m_all : RedCFM P,
          if m_all.2 = (false, some y) then
            ∑ m_t : P.M, ∑ b : P.B,
              ‖∑ x : A'', ∑ b' : P.B,
                V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                  ψ_S0.ofLp (x, m_t, b')‖ ^ 2
          else 0) ≤ P.aliceCheatProb S₀ y y := by
      intro y
      have hS0 : P.aliceCheatProb S₀ y y =
          ∑ a' : A', ∑ m_all : RedCFM P,
            if guessOf (a', m_all) = y then
              ∑ m_t : P.M, ∑ b : P.B,
                ‖∑ x : A'', ∑ b' : P.B,
                  V (a', m_all) x * povmDilationUnitary P.measB false (b, y) (b', false) *
                    ψ_S0.ofLp (x, m_t, b')‖ ^ 2
            else 0 := by
        exact (P.aliceCheatProb_ofFintype A'' initA₀ hinitA₀_norm uA₀ huA₀_mem measA₀ y y).trans
          (redRabinToCF_alice_isometry_prob P V hV_iso guessOf ψ_S0 y)
      rw [hS0]
      refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun m_all _ => ?_
      by_cases hm : m_all.2 = (false, some y)
      · have hg : guessOf (a', m_all) = y := by
          dsimp only [guessOf]; rw [hm]; cases y <;> rfl
        simp [hm, hg]
      · simp only [hm, ↓reduceIte]
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        · exact le_rfl
    rw [hLHS, rotAliceSuccessProb_eq]
    have hsum_le := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hy_le y
    linarith
  have hS0_le : rotAliceSuccessProb P S₀ ≤ rotAliceCheatingProb P :=
    rotAliceSuccessProb_le_cheatingProb P S₀
  linarith

/-! ### Lower Bound: `1/2 + (1/2) P_A^* ≤ P_{A,0}` -/

private theorem redRabinToCF_aliceCheatingProb_ge (P : ROTProtocol) :
    1 / 2 + (1 / 2) * rotAliceCheatingProb P ≤ cfAliceCheatingProb (redRabinToCF P) false := by
  have hbound : ∀ S₀ : CheatingAlice P Bool,
      1 / 2 + (1 / 2) * rotAliceSuccessProb P S₀ ≤ cfAliceCheatingProb (redRabinToCF P) false := by
    intro S₀
    let A₀ := Fin (S₀.ancDim + 1)
    let A' := A₀ × Bool
    let initA' : EuclideanSpace ℂ A' := prodState S₀.initA (basisKet false)
    have hinitA'_norm : ‖initA'‖ = 1 := by
      rw [norm_prodState, S₀.initA_norm, norm_basisKet, mul_one]
    let eAM : (A' × RedCFM P) ≃ (A₀ × P.M) × (Bool × (Bool × (Bool × Option Bool))) :=
      { toFun := fun ⟨⟨a₀, g⟩, ⟨m, m_b⟩, m_ag⟩ => ⟨⟨a₀, m⟩, g, m_b, m_ag⟩
        invFun := fun ⟨⟨a₀, m⟩, g, m_b, m_ag⟩ => ⟨⟨a₀, g⟩, ⟨m, m_b⟩, m_ag⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eADil : (A' × RedCFM P) ≃ (A₀ × Bool) × RedCFM P :=
      { toFun := fun p => p
        invFun := fun p => p
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let permA2 : Equiv.Perm (A' × RedCFM P) :=
      { toFun := fun ⟨⟨a₀, g⟩, ⟨m, m_b⟩, m_ag⟩ =>
          let msg : Bool × Option Bool := if m_b then (true, none) else (false, some g)
          ⟨⟨a₀, g⟩, ⟨m, m_b⟩, pairPerm msg m_ag⟩
        invFun := fun ⟨⟨a₀, g⟩, ⟨m, m_b⟩, m_ag⟩ =>
          let msg : Bool × Option Bool := if m_b then (true, none) else (false, some g)
          ⟨⟨a₀, g⟩, ⟨m, m_b⟩, pairPerm msg m_ag⟩
        left_inv := fun ⟨⟨a₀, g⟩, ⟨m, m_b⟩, m_ag⟩ => by
          dsimp only
          exact Prod.ext rfl (Prod.ext rfl (pairPerm_involutive _ _))
        right_inv := fun ⟨⟨a₀, g⟩, ⟨m, m_b⟩, m_ag⟩ => by
          dsimp only
          exact Prod.ext rfl (Prod.ext rfl (pairPerm_involutive _ _)) }
    let uA' : Fin (P.rounds + 2) → Matrix (A' × RedCFM P) (A' × RedCFM P) ℂ := fun k =>
      if hk : k.1 < P.rounds then
        embedUnitary eAM (S₀.unitaryA ⟨k.1, hk⟩)
      else if k.1 = P.rounds then
        embedUnitary eADil (povmDilationUnitary S₀.measA false)
      else
        permUnitary permA2
    have huA'_mem : ∀ k, uA' k ∈ unitaryGroup (A' × RedCFM P) ℂ := fun k => by
      dsimp only [uA']; split_ifs with hk hkr
      · exact embedUnitary_mem_unitaryGroup _ (S₀.unitaryA_mem ⟨k.1, hk⟩)
      · exact embedUnitary_mem_unitaryGroup _ (povmDilationUnitary_mem_unitaryGroup S₀.measA false)
      · exact permUnitary_mem_unitaryGroup _
    let S := CheatingAlice.ofFintype (redRabinToCF P) A' initA' hinitA'_norm uA' huA'_mem
      (POVM.const ())
    have hS_val : (redRabinToCF P).aliceCheatBobMarg S (some false) =
        1 / 2 + (1 / 2) * rotAliceSuccessProb P S₀ := by
      let ψ_S0 := P.aliceCheatState S₀
      let ψ_init' : EuclideanSpace ℂ (A' × (RedCFM P × RedCFB P)) :=
        prodState initA' (prodState (redInitM P) (redInitB P))
      have hrunP : ∀ (k : ℕ) (hk : k ≤ P.rounds),
          ∀ (a₀ : A₀) (g : Bool) (m : P.M) (m_b : Bool) (m_ag : Bool × Option Bool)
            (b : P.B) (m_t : P.M) (y b_c : Bool) (b_ag : Bool × Option Bool),
            (runRounds k (fun i => uA' ⟨i.1, by omega⟩) (fun i => redUnitaryB P ⟨i.1, by omega⟩)
              ψ_init').ofLp ((a₀, g), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
            (if k = P.rounds ∧ 0 < P.rounds then
              (runRounds k (fun i => S₀.unitaryA ⟨i.1, by omega⟩)
                (fun i => P.unitaryB ⟨i.1, by omega⟩)
                (prodState S₀.initA (prodState P.initM P.initB))).ofLp (a₀, m_t, b) * P.initM.ofLp m
             else
              (runRounds k (fun i => S₀.unitaryA ⟨i.1, by omega⟩)
                (fun i => P.unitaryB ⟨i.1, by omega⟩)
                (prodState S₀.initA (prodState P.initM P.initB))).ofLp (a₀, m, b) *
                P.initM.ofLp m_t) *
              (if g = false ∧ m_b = false ∧ m_ag = (false, none) ∧
                  y = false ∧ b_ag = (false, none)
               then plusKet.ofLp b_c else 0) := by
        intro k
        induction k with
        | zero =>
          intro _ a₀ g m m_b m_ag b m_t y b_c b_ag
          rw [runRounds_zero, runRounds_zero]
          have h0f : ¬ (0 = P.rounds ∧ 0 < P.rounds) := by omega
          simp only [h0f, ↓reduceIte, ψ_init', redInitM, redInitB, initA', prodState_apply,
            basisKet_apply]
          split_ifs <;> simp_all
          ring
        | succ k ih =>
          intro hk a₀ g m m_b m_ag b m_t y b_c b_ag
          have hklt : k < P.rounds := hk
          have hne : ¬ (k = P.rounds ∧ 0 < P.rounds) := by omega
          have hprev := ih (Nat.le_of_succ_le hk)
          simp only [hne, ↓reduceIte] at hprev
          rw [runRounds_succ, runRounds_succ]
          simp only [Fin.val_last, Fin.val_castSucc]
          have hstepA : ∀ (a₁ : A₀) (m₁ : P.M) (b₁ : P.B) (m_t₁ : P.M),
              (applyMat (liftA (uA' ⟨k, by omega⟩))
                (runRounds k (fun i => uA' ⟨i.1, by omega⟩)
                  (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init')).ofLp
                  ((a₁, g), (((m₁, m_b), m_ag), ((b₁, m_t₁), ((y, b_c), b_ag)))) =
              (applyMat (liftA (S₀.unitaryA ⟨k, hklt⟩))
                (runRounds k (fun i => S₀.unitaryA ⟨i.1, by omega⟩)
                  (fun i => P.unitaryB ⟨i.1, by omega⟩)
                  (prodState S₀.initA (prodState P.initM P.initB)))).ofLp (a₁, m₁, b₁) *
                P.initM.ofLp m_t₁ *
                (if g = false ∧ m_b = false ∧ m_ag = (false, none) ∧
                    y = false ∧ b_ag = (false, none)
                 then plusKet.ofLp b_c else 0) := by
            intro a₁ m₁ b₁ m_t₁
            have hUA : uA' ⟨k, by omega⟩ = embedUnitary eAM (S₀.unitaryA ⟨k, hklt⟩) := by
              simp only [uA', hklt, ↓reduceDIte]
            rw [hUA, applyMat_liftA_embedUnitary, applyMat_liftA_apply]
            simp only [eAM, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
            simp_rw [hprev]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a'' _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m'' _ => by ring
          have hstepB_inner : ∀ (m₁ m_t₁ : P.M),
              (applyMat (liftB (embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩)))
                (applyMat (liftA (uA' ⟨k, by omega⟩))
                  (runRounds k (fun i => uA' ⟨i.1, by omega⟩)
                    (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init'))).ofLp
                  ((a₀, g), (((m₁, m_b), m_ag), ((b, m_t₁), ((y, b_c), b_ag)))) =
              (applyMat (liftB (P.unitaryB ⟨k, hklt⟩))
                (applyMat (liftA (S₀.unitaryA ⟨k, hklt⟩))
                  (runRounds k (fun i => S₀.unitaryA ⟨i.1, by omega⟩)
                    (fun i => P.unitaryB ⟨i.1, by omega⟩)
                    (prodState S₀.initA (prodState P.initM P.initB))))).ofLp (a₀, m₁, b) *
                P.initM.ofLp m_t₁ *
                (if g = false ∧ m_b = false ∧ m_ag = (false, none) ∧
                    y = false ∧ b_ag = (false, none)
                 then plusKet.ofLp b_c else 0) := by
            intro m₁ m_t₁
            rw [applyMat_liftB_embedUnitary, applyMat_liftB_apply]
            simp only [redEquivMB_apply, redEquivMB_symm_apply,
              Fintype.sum_prod_type]
            simp_rw [hstepA]
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m'' _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b'' _ => by ring
          by_cases hlast : k + 1 = P.rounds
          · have hpos : 0 < P.rounds := by omega
            simp only [hlast, hpos, and_self, ↓reduceIte]
            have hUB : redUnitaryB P ⟨k, by omega⟩ =
                permUnitary (redPermSwapM P) *
                  embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩) := by
              simp only [redUnitaryB_eq, hklt, hlast, ↓reduceDIte, ↓reduceIte]
            rw [hUB, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
            exact hstepB_inner m_t m
          · have hne' : ¬ (k + 1 = P.rounds ∧ 0 < P.rounds) := fun h => hlast h.1
            simp only [hne', ↓reduceIte]
            have hUB : redUnitaryB P ⟨k, by omega⟩ =
                embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩) := by
              simp only [redUnitaryB_eq, hklt, hlast, ↓reduceDIte, ↓reduceIte]
            rw [hUB]
            exact hstepB_inner m m_t
      let ψ_fin := runRounds (P.rounds + 2) uA' (redUnitaryB P) ψ_init'
      have hfin_apply : ∀ (a₀ : A₀) (g : Bool) (m : P.M) (m_b : Bool)
          (m_ag : Bool × Option Bool) (b : P.B) (m_t : P.M) (y b_c : Bool)
          (b_ag : Bool × Option Bool),
          ψ_fin.ofLp ((a₀, g), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
          if m_b = b_c ∧
             m_ag = (if b_c then (true, none) else (false, some g)) ∧
             b_ag = (if b_c then (true, none) else (false, some g)) then
            plusKet.ofLp b_c * P.initM.ofLp m *
              ∑ a' : A₀, ∑ b' : P.B,
                povmDilationUnitary S₀.measA false (a₀, g) (a', false) *
                povmDilationUnitary P.measB false (b, y) (b', false) *
                ψ_S0.ofLp (a', m_t, b')
          else 0 := by
        intro a₀ g m m_b m_ag b m_t y b_c b_ag
        let ψ_P := runRounds P.rounds (fun i => uA' ⟨i.1, by omega⟩)
          (fun i => redUnitaryB P ⟨i.1, by omega⟩) ψ_init'
        have hψP : ∀ a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁,
            ψ_P.ofLp ((a₁, g₁), (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁)))) =
            ψ_S0.ofLp (a₁, m_t₁, b₁) * P.initM.ofLp m₁ *
              (if g₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
                  y₁ = false ∧ b_ag₁ = (false, none)
               then plusKet.ofLp b_c₁ else 0) := by
          intro a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁
          have h0 := hrunP P.rounds le_rfl a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁
          have hS0eq : runRounds P.rounds (fun i => S₀.unitaryA ⟨i.1, i.2⟩)
              (fun i => P.unitaryB ⟨i.1, i.2⟩)
              (prodState S₀.initA (prodState P.initM P.initB)) = ψ_S0 := by
            dsimp only [ψ_S0]; rw [P.aliceCheatState_eq]
          rw [hS0eq] at h0
          dsimp only [ψ_P]
          by_cases hpos : 0 < P.rounds
          · simpa [hpos] using h0
          · have hR0 : P.rounds = 0 := Nat.eq_zero_of_not_pos hpos
            simp only [hpos, and_false, ↓reduceIte] at h0
            have hst : ψ_S0 = prodState S₀.initA (prodState P.initM P.initB) := by
              dsimp only [ψ_S0]; rw [P.aliceCheatState_eq, runRounds_cast hR0, runRounds_zero]
            rw [h0, hst]; simp only [prodState_apply]; ring
        have hstep1A : ∀ a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁,
            (applyMat (liftA (uA' ⟨P.rounds, by omega⟩)) ψ_P).ofLp
              ((a₁, g₁), (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁)))) =
            if m_b₁ = false ∧ m_ag₁ = (false, none) ∧ y₁ = false ∧ b_ag₁ = (false, none) then
              plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                ∑ a' : A₀, povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                  ψ_S0.ofLp (a', m_t₁, b₁)
            else 0 := by
          intro a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁
          have hUA : uA' ⟨P.rounds, by omega⟩ =
              embedUnitary eADil (povmDilationUnitary S₀.measA false) := by
            simp [uA']
          rw [hUA, applyMat_liftA_embedUnitary]
          simp only [eADil, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
          simp_rw [hψP]
          by_cases hcond : m_b₁ = false ∧ m_ag₁ = (false, none) ∧
              y₁ = false ∧ b_ag₁ = (false, none)
          · conv_rhs => simp only [hcond, and_self, ↓reduceIte]
            have hg : ∀ a' : A₀,
                (∑ g' : Bool, povmDilationUnitary S₀.measA false (a₁, g₁) (a', g') *
                  (ψ_S0.ofLp (a', m_t₁, b₁) * P.initM.ofLp m₁ *
                    if g' = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
                       y₁ = false ∧ b_ag₁ = (false, none) then plusKet.ofLp b_c₁ else 0)) =
                plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                  (povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                    ψ_S0.ofLp (a', m_t₁, b₁)) := by
              intro a'
              rw [Finset.sum_eq_single false]
              · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, ↓reduceIte]
                ring
              · intro x _ hne; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            calc ∑ a' : A₀, ∑ g' : Bool,
                  povmDilationUnitary S₀.measA false (a₁, g₁) (a', g') *
                    (ψ_S0.ofLp (a', m_t₁, b₁) * P.initM.ofLp m₁ *
                      if g' = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
                         y₁ = false ∧ b_ag₁ = (false, none) then plusKet.ofLp b_c₁ else 0)
                = ∑ a' : A₀, plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                    (povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                      ψ_S0.ofLp (a', m_t₁, b₁)) := Finset.sum_congr rfl fun a' _ => hg a'
              _ = plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                    ∑ a' : A₀, povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                      ψ_S0.ofLp (a', m_t₁, b₁) := (Finset.mul_sum _ _ _).symm
          · conv_rhs => simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun g' _ => ?_
            have hfalse : ¬ (g' = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
                y₁ = false ∧ b_ag₁ = (false, none)) := fun h => hcond h.2
            simp only [hfalse, ↓reduceIte, mul_zero]
        have hstep1 : ∀ a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁,
            (applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
              (applyMat (liftA (uA' ⟨P.rounds, by omega⟩)) ψ_P)).ofLp
              ((a₁, g₁), (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁)))) =
            if m_b₁ = b_c₁ ∧ m_ag₁ = (false, none) ∧ b_ag₁ = (false, none) then
              plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                ∑ a' : A₀, ∑ b' : P.B,
                  povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                  povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                  ψ_S0.ofLp (a', m_t₁, b')
            else 0 := by
          intro a₁ g₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁
          have hUB : redUnitaryB P ⟨P.rounds, by omega⟩ =
              permUnitary (redPermBCoin P) *
                embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false) := by
            simp [redUnitaryB_eq]
          rw [hUB, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
          have hsymm : (redPermBCoin P).symm
              (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁))) =
              (((m₁, xor m_b₁ b_c₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁))) := rfl
          rw [hsymm, applyMat_liftB_embedUnitary]
          simp only [redEquivBDil_apply, redEquivBDil_symm_apply,
            Fintype.sum_prod_type]
          simp_rw [hstep1A]
          have hxor : xor m_b₁ b_c₁ = false ↔ m_b₁ = b_c₁ := by cases m_b₁ <;> cases b_c₁ <;> decide
          by_cases hcond : m_b₁ = b_c₁ ∧ m_ag₁ = (false, none) ∧ b_ag₁ = (false, none)
          · conv_rhs => simp only [hcond, and_self, ↓reduceIte]
            have hcond' : xor m_b₁ b_c₁ = false ∧ m_ag₁ = (false, none) ∧
                b_ag₁ = (false, none) := ⟨hxor.mpr hcond.1, hcond.2.1, hcond.2.2⟩
            have hy : ∀ b' : P.B,
                (∑ y' : Bool, povmDilationUnitary P.measB false (b₁, y₁) (b', y') *
                  if xor m_b₁ b_c₁ = false ∧ m_ag₁ = (false, none) ∧
                     y' = false ∧ b_ag₁ = (false, none) then
                    plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                      ∑ a' : A₀, povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                        ψ_S0.ofLp (a', m_t₁, b')
                  else 0) =
                plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                  ∑ a' : A₀,
                    povmDilationUnitary S₀.measA false (a₁, g₁) (a', false) *
                    povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
                    ψ_S0.ofLp (a', m_t₁, b') := by
              intro b'
              rw [Finset.sum_eq_single false]
              · simp only [hcond'.1, hcond'.2.1, hcond'.2.2, and_self, ↓reduceIte, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a' _ => by ring
              · intro x _ hne; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            simp_rw [hy, ← Finset.mul_sum]
            rw [Finset.sum_comm]
          · conv_rhs => simp only [hcond, ↓reduceIte]
            refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y' _ => ?_
            have hfalse : ¬ (xor m_b₁ b_c₁ = false ∧ m_ag₁ = (false, none) ∧
                y' = false ∧ b_ag₁ = (false, none)) := by
              rintro ⟨h1, h2, _, h3⟩; exact hcond ⟨hxor.mp h1, h2, h3⟩
            simp only [hfalse, ↓reduceIte, mul_zero]
        dsimp only [ψ_fin]
        rw [runRounds_succ, runRounds_succ]
        have hUA2 : uA' (Fin.last (P.rounds + 1)) = permUnitary permA2 := by
          simp [uA', Fin.last]
        have hUB2 : redUnitaryB P (Fin.last (P.rounds + 1)) = permUnitary (redPermB2 P) := by
          simp [redUnitaryB_eq, Fin.last]
        rw [hUA2, hUB2, applyMat_liftB_permUnitary_apply, applyMat_liftA_permUnitary_apply]
        have hsB : (redPermB2 P).symm (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))) =
            (((m, m_b), m_ag), ((b, m_t), ((y, b_c), pairPerm m_ag b_ag))) := rfl
        have hsA : permA2.symm ((a₀, g), ((m, m_b), m_ag)) =
            ((a₀, g), ((m, m_b), pairPerm (if m_b then (true, none) else (false, some g)) m_ag)) :=
          rfl
        rw [hsB, hsA]
        change (applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
          (applyMat (liftA (uA' ⟨P.rounds, by omega⟩)) ψ_P)).ofLp _ = _
        rw [hstep1]
        set msg : Bool × Option Bool := if b_c then (true, none) else (false, some g)
        have hiff : (m_b = b_c ∧
            pairPerm (if m_b then (true, none) else (false, some g)) m_ag = (false, none) ∧
            pairPerm m_ag b_ag = (false, none)) ↔
            (m_b = b_c ∧ m_ag = msg ∧ b_ag = msg) := by
          constructor
          · rintro ⟨rfl, h2, h3⟩
            have hm : m_ag = msg := (pairPerm_eq_default_iff msg m_ag).mp h2
            subst hm
            exact ⟨rfl, rfl, (pairPerm_eq_default_iff msg b_ag).mp h3⟩
          · rintro ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, (pairPerm_eq_default_iff msg msg).mpr rfl,
              (pairPerm_eq_default_iff msg msg).mpr rfl⟩
        exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
      rw [(redRabinToCF P).aliceCheatBobMarg_eq, Fintype.sum_unique]
      have hmarg_eq : (redRabinToCF P).aliceCheatProb S () (some false) =
          jointProb (M := RedCFM P) ((POVM.basis (ι := A')).map fun _ => ())
            ((POVM.basis (ι := RedCFB P)).map redCFBobOut) ψ_fin () (some false) := by
        have h1 := (redRabinToCF P).aliceCheatProb_ofFintype A' initA' hinitA'_norm uA' huA'_mem
          (POVM.const ()) () (some false)
        exact h1.trans (by rw [povm_const_eq_basis_map]; rfl)
      rw [hmarg_eq, jointProb_basis_map]
      have hexpand_S : ∀ (F : A' × (RedCFM P × RedCFB P) → ℝ),
          (∑ p : A' × (RedCFM P × RedCFB P), F p) =
          ∑ a₀ : A₀, ∑ g : Bool, ∑ m : P.M, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool,
            ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool, ∑ b_ag : Bool × Option Bool,
            F ((a₀, g), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) := by
        intro F
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₀ _ => Finset.sum_congr rfl fun g _ => ?_
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m_b _ =>
          Finset.sum_congr rfl fun m_ag _ => expand_redCFB_sum _
      rw [hexpand_S]
      simp only [true_and]
      have hnormM : ∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, P.initM_norm, one_pow]
      have hmid : ∀ a₀ g m b m_t y b_c,
          (∑ m_b : Bool, ∑ m_ag : Bool × Option Bool, ∑ b_ag : Bool × Option Bool,
            if redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some false then
              ‖ψ_fin.ofLp ((a₀, g), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
            else 0) =
          let msg : Bool × Option Bool := if b_c then (true, none) else (false, some g)
          if (if redCFConsistent y msg.1 msg.2 then some (xor msg.1 b_c) else none) = some false
          then
            (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 *
              ‖∑ a' : A₀, ∑ b' : P.B,
                povmDilationUnitary S₀.measA false (a₀, g) (a', false) *
                povmDilationUnitary P.measB false (b, y) (b', false) *
                ψ_S0.ofLp (a', m_t, b')‖ ^ 2
          else 0 := by
        intro a₀ g m b m_t y b_c
        set msg : Bool × Option Bool := if b_c then (true, none) else (false, some g)
        rw [Finset.sum_eq_single b_c]
        · rw [Finset.sum_eq_single msg]
          · rw [Finset.sum_eq_single msg]
            · rw [hfin_apply, redCFBobOut_eq_val]
              simp only [msg, and_self, ↓reduceIte, norm_mul, mul_pow, norm_plusKet_sq]
            · intro x _ hne; rw [hfin_apply]; simp [msg] at hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hne
            refine Finset.sum_eq_zero fun b_ag _ => ?_
            rw [hfin_apply]; simp [msg] at hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hne
          refine Finset.sum_eq_zero fun m_ag _ => Finset.sum_eq_zero fun b_ag _ => ?_
          rw [hfin_apply]; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hswap10 : ∀ {X : Type} [Fintype X]
          (F : A₀ → Bool → P.M → Bool → X → P.B → P.M → Bool → Bool → X → ℝ),
          (∑ a₀, ∑ g, ∑ m, ∑ m_b, ∑ m_ag, ∑ b, ∑ m_t, ∑ y, ∑ b_c, ∑ b_ag,
            F a₀ g m m_b m_ag b m_t y b_c b_ag) =
          ∑ b_c, ∑ g, ∑ y, ∑ a₀, ∑ m, ∑ b, ∑ m_t, ∑ m_b, ∑ m_ag, ∑ b_ag,
            F a₀ g m m_b m_ag b m_t y b_c b_ag := by
        intro X _ F
        let e : (A₀ × Bool × P.M × Bool × X × P.B × P.M × Bool × Bool × X) ≃
            (Bool × Bool × Bool × A₀ × P.M × P.B × P.M × Bool × X × X) :=
          { toFun := fun ⟨a₀, g, m, m_b, m_ag, b, m_t, y, b_c, b_ag⟩ =>
              ⟨b_c, g, y, a₀, m, b, m_t, m_b, m_ag, b_ag⟩
            invFun := fun ⟨b_c, g, y, a₀, m, b, m_t, m_b, m_ag, b_ag⟩ =>
              ⟨a₀, g, m, m_b, m_ag, b, m_t, y, b_c, b_ag⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
          e.sum_comp (fun q => F q.2.2.2.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2.2.2.1
            q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.1 q.1 q.2.2.2.2.2.2.2.2.2)
      rw [hswap10 (X := Bool × Option Bool)]
      have hcollapse : ∀ b_c g y : Bool,
          (∑ a₀ : A₀, ∑ m : P.M, ∑ b : P.B, ∑ m_t : P.M, ∑ m_b : Bool,
            ∑ m_ag : Bool × Option Bool, ∑ b_ag : Bool × Option Bool,
            if redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some false then
              ‖ψ_fin.ofLp ((a₀, g), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
            else 0) =
          let msg : Bool × Option Bool := if b_c then (true, none) else (false, some g)
          if (if redCFConsistent y msg.1 msg.2 then some (xor msg.1 b_c) else none) = some false
          then (1 / 2) * P.aliceCheatProb S₀ g y else 0 := by
        intro b_c g y
        simp_rw [hmid]
        set msg : Bool × Option Bool := if b_c then (true, none) else (false, some g)
        by_cases hc :
            (if redCFConsistent y msg.1 msg.2 then some (xor msg.1 b_c) else none) = some false
        · simp only [hc, ↓reduceIte]
          have h1 : ∀ a₀ m,
              (∑ b : P.B, ∑ m_t : P.M, (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 *
                ‖∑ a' : A₀, ∑ b' : P.B,
                  povmDilationUnitary S₀.measA false (a₀, g) (a', false) *
                  povmDilationUnitary P.measB false (b, y) (b', false) *
                  ψ_S0.ofLp (a', m_t, b')‖ ^ 2) =
              ((1 / 2) * ‖P.initM.ofLp m‖ ^ 2) *
                (∑ m_t : P.M, ∑ b : P.B,
                  ‖∑ a' : A₀, ∑ b' : P.B,
                    povmDilationUnitary S₀.measA false (a₀, g) (a', false) *
                    povmDilationUnitary P.measB false (b, y) (b', false) *
                    ψ_S0.ofLp (a', m_t, b')‖ ^ 2) := by
            intro a₀ m
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m_t _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, hnormM, mul_one]
          congr 1
          rw [P.aliceCheatProb_eq]
          exact povmDilation_joint_sum S₀.measA false g P.measB false y ψ_S0
        · simp [hc]
      simp_rw [hcollapse]
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have htrue : (∑ g : Bool, ∑ y : Bool,
          if (if redCFConsistent y true none then some (xor true true) else none) = some false
          then (1 / 2) * P.aliceCheatProb S₀ g y else 0) = 1 / 2 := by
        have hok : ∀ y : Bool,
            (if redCFConsistent y true none then some (xor true true) else none) = some false :=
          fun y => by cases y <;> decide
        simp only [hok, ↓reduceIte, ← Finset.mul_sum, P.sum_aliceCheatProb S₀, mul_one]
      have hfalse : (∑ g : Bool, ∑ y : Bool,
          if (if redCFConsistent y false (some g) then some (xor false false) else none) =
            some false
          then (1 / 2) * P.aliceCheatProb S₀ g y else 0) = (1 / 2) * rotAliceSuccessProb P S₀ := by
        have hok : ∀ g y : Bool,
            (if redCFConsistent y false (some g) then some (xor false false) else none) =
              some false ↔ g = y := fun g y => by cases g <;> cases y <;> decide
        rw [rotAliceSuccessProb_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single g]
        · simp only [hok g g, ↓reduceIte]
        · intro y _ hne; simp only [hok g y, Ne.symm hne, ↓reduceIte]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [htrue, hfalse]
    exact hS_val ▸ aliceCheatBobMarg_le_cfAliceCheatingProb (redRabinToCF P) S false
  have hle : rotAliceCheatingProb P ≤ 2 * (cfAliceCheatingProb (redRabinToCF P) false - 1 / 2) :=
    rotAliceCheatingProb_le fun S₀ => by linarith [hbound S₀]
  linarith

/-- Lemma 1.8 Part 1 (`lemma:LB`, `main.tex:575-583, 847-857`): dishonest Alice's cheating
probability for `HEADS` (`0`) in Protocol 5 is `P_{A,0} = 1/2 + (1/2) P_A^*`. -/
theorem redRabinToCF_aliceCheatingProb (P : ROTProtocol) :
    cfAliceCheatingProb (redRabinToCF P) false = 1 / 2 + (1 / 2) * rotAliceCheatingProb P :=
  le_antisymm (redRabinToCF_aliceCheatingProb_le P) (redRabinToCF_aliceCheatingProb_ge P)

end Papers.arxiv_2507_04015
