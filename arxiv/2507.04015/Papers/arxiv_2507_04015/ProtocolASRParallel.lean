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

public import Papers.arxiv_2507_04015.ProtocolASR

/-!
# Protocol 4 (Parallel `N - ⌊√N⌋`-Instance Formulation) and Completeness

Formalizes Protocol 4 (`protocol:ROTFrom12ASR`, `main.tex:458-495`) directly as a parallel protocol
producing `N - ⌊√N⌋` Rabin oblivious transfer instances for any `N : ℕ`:

* Bob prepares `N` two-qubit states `|Ψ_{x_i}⟩` (`i ∈ Fin N`) and sends them to Alice.
* Alice chooses a uniformly random subset `S ⊆ Fin N` of size `⌊√N⌋` and sends **only `S`** to Bob
  (never revealing any untested index).
* Bob announces the test states `x_S : TestAnn N` for `j ∈ S` and the bit choices
  `p_{Sᶜ} : UntestedIdx N → Bool` for all `j ∉ S`.
* Alice tests the `⌊√N⌋` states in `S`, explicitly **aborting** (`none`) if any outcome is
  inconsistent, and otherwise outputs the `N - ⌊√N⌋` ROT results `some g` (`g : UntestedIdx N →
  Option Bool`) obtained by measuring each untested site in `Z ⊗ X`.
* Bob outputs `y : UntestedIdx N → Bool` (`y r = selectBit (x (untestedIndex S r)) (p_r)`).

## Main definitions

* `protocolASRParallel`: literal parallel Protocol 4 (`main.tex:458-495`) for all `N : ℕ`.
* `splitTestEquiv`: canonical partition `Fin (Nat.sqrt N) ⊕ UntestedIdx N ≃ Fin N` induced by `S`.

## Main results

* `splitTestEquiv`, `prod_fin_splitTest`: canonical partition and product splitting.
* `asrParallelPassEffect_sum_single`: marginalizes all untested outcomes except `r₀`.
* Completeness is proved in `ProtocolASRParallelComplete.lean`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Partitioning `Fin N` into tested (`S`) and untested (`Sᶜ`) indices -/

/-- Canonical equivalence partitioning `Fin N` into the `⌊√N⌋` tested positions (`S`) and the
`N - ⌊√N⌋` untested positions (`Sᶜ`). -/
@[expose] noncomputable def splitTestEquiv {N : ℕ} (S : TestSubset N) :
    (Fin (Nat.sqrt N) ⊕ UntestedIdx N) ≃ Fin N :=
  Equiv.ofBijective
    (fun s => match s with | Sum.inl k => testedIndex S k | Sum.inr r => untestedIndex S r)
    (by
      have hinj : Function.Injective (fun s => match s with
          | Sum.inl k => testedIndex S k | Sum.inr r => untestedIndex S r) := by
        intro s₁ s₂ h
        rcases s₁ with k₁ | r₁ <;> rcases s₂ with k₂ | r₂
        · exact congrArg Sum.inl ((testedIndex S).injective h)
        · exact absurd h (testedIndex_ne_untestedIndex S k₁ r₂)
        · exact absurd h.symm (testedIndex_ne_untestedIndex S k₂ r₁)
        · exact congrArg Sum.inr ((untestedIndex S).injective h)
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
        simp only [Fintype.card_sum, Fintype.card_fin]
        have hle : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
        omega⟩)

@[simp] theorem splitTestEquiv_inl {N : ℕ} (S : TestSubset N) (k : Fin (Nat.sqrt N)) :
    splitTestEquiv S (Sum.inl k) = testedIndex S k := rfl

@[simp] theorem splitTestEquiv_inr {N : ℕ} (S : TestSubset N) (r : UntestedIdx N) :
    splitTestEquiv S (Sum.inr r) = untestedIndex S r := rfl

theorem splitTestEquiv_symm_tested {N : ℕ} (S : TestSubset N) (k : Fin (Nat.sqrt N)) :
    (splitTestEquiv S).symm (testedIndex S k) = Sum.inl k :=
  (splitTestEquiv S).symm_apply_apply (Sum.inl k)

theorem splitTestEquiv_symm_untested {N : ℕ} (S : TestSubset N) (r : UntestedIdx N) :
    (splitTestEquiv S).symm (untestedIndex S r) = Sum.inr r :=
  (splitTestEquiv S).symm_apply_apply (Sum.inr r)

theorem prod_fin_splitTest {N : ℕ} {α : Type*} [CommMonoid α] (S : TestSubset N)
    (f : Fin N → α) :
    (∏ i : Fin N, f i) =
      (∏ k : Fin (Nat.sqrt N), f (testedIndex S k)) *
        (∏ r : UntestedIdx N, f (untestedIndex S r)) := by
  rw [← Equiv.prod_comp (splitTestEquiv S), Fintype.prod_sum_type]
  rfl

/-! ### Parallel Protocol 4 Registers, Unitaries, and POVMs (`main.tex:458-495`) -/

/-- Alice's private register in parallel Protocol 4: received `N` two-qubit states, chosen test
subset `S`, and received `(x_S, p_{Sᶜ})`. -/
abbrev ASRAParallel (N : ℕ) : Type :=
  QReg N × TestSubset N × (TestAnn N × (UntestedIdx N → Bool))

/-- Shared message register in parallel Protocol 4: `N` two-qubit states, test subset `S`, and
classical announcements `(x_S, p_{Sᶜ})`. -/
abbrev ASRMsgParallel (N : ℕ) : Type :=
  QReg N × TestSubset N × (TestAnn N × (UntestedIdx N → Bool))

/-- Bob's private register in parallel Protocol 4: prepared `QReg N` states, bit pairs `x`,
bit choices `p`, and decohered subset `S`. -/
abbrev ASRBParallel (N : ℕ) : Type :=
  QReg N × (Fin N → Bool × Bool) × (Fin N → Bool) × TestSubset N

/-- Default message register basis state for parallel Protocol 4 (valid for all `N : ℕ`). -/
@[expose] def defaultASRMsgParallel (N : ℕ) : ASRMsgParallel N :=
  (fun _ => (false, false), defaultTestSubset N, (fun _ => (false, false), fun _ => false))

theorem defaultASRMsgParallel_eq (N : ℕ) :
    defaultASRMsgParallel N =
      (fun _ => (false, false), defaultTestSubset N, (fun _ => (false, false), fun _ => false)) :=
  rfl

/-- Alice's initial state in parallel Protocol 4: uniform over `S : TestSubset N`. -/
@[expose] noncomputable def asrParallelInitA (N : ℕ) : EuclideanSpace ℂ (ASRAParallel N) :=
  let _ : DecidableEq (QReg N) := Classical.decEq _
  let _ : DecidableEq (TestAnn N) := Classical.decEq _
  let _ : DecidableEq (UntestedIdx N → Bool) := Classical.decEq _
  WithLp.toLp 2 fun a =>
    if a.1 = (fun _ => (false, false)) ∧ a.2.2 = (fun _ => (false, false), fun _ => false) then
      ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹
    else 0

theorem asrParallelInitA_apply (N : ℕ) (a : ASRAParallel N) :
    let _ : DecidableEq (QReg N) := Classical.decEq _
    let _ : DecidableEq (TestAnn N) := Classical.decEq _
    let _ : DecidableEq (UntestedIdx N → Bool) := Classical.decEq _
    (asrParallelInitA N).ofLp a =
      if a.1 = (fun _ => (false, false)) ∧ a.2.2 = (fun _ => (false, false), fun _ => false) then
        ((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹
      else 0 := rfl

theorem norm_asrParallelInitA (N : ℕ) : ‖asrParallelInitA N‖ = 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card (TestSubset N) : ℝ) := by
    exact_mod_cast card_testSubset_pos N
  have hinv : ‖((Real.sqrt (Fintype.card (TestSubset N) : ℝ) : ℝ) : ℂ)⁻¹‖ ^ 2 =
      (Fintype.card (TestSubset N) : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (le_of_lt hpos)]
  have hsq : ‖asrParallelInitA N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum :
        (∑ a : ASRAParallel N, ‖(asrParallelInitA N).ofLp a‖ ^ 2) =
        ∑ S : TestSubset N, (Fintype.card (TestSubset N) : ℝ)⁻¹ := by
      let e : ASRAParallel N ≃
          (TestSubset N × (QReg N × (TestAnn N × (UntestedIdx N → Bool)))) :=
        { toFun := fun ⟨q, S, xp⟩ => (S, (q, xp))
          invFun := fun ⟨S, q, xp⟩ => (q, S, xp)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.sum_eq_single ((fun _ => (false, false)),
          (fun _ => (false, false), fun _ => false))]
      · simp only [e, Equiv.coe_fn_symm_mk, asrParallelInitA_apply, true_and, ite_true, hinv]
      · intro qxp _ hne
        have hnot : ¬ (qxp.1 = (fun _ => (false, false)) ∧
            qxp.2 = (fun _ => (false, false), fun _ => false)) := by
          intro ⟨h1, h2⟩; exact hne (Prod.ext h1 h2)
        simp [e, asrParallelInitA_apply, hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hpos)]
  nlinarith [norm_nonneg (asrParallelInitA N)]

/-- Bob's initial state in parallel Protocol 4: uniform over `x : Fin N → Bool × Bool` and
`p : Fin N → Bool`, preparing `⊗_i |Ψ_{x_i}⟩`. -/
@[expose] noncomputable def asrParallelInitB (N : ℕ) : EuclideanSpace ℂ (ASRBParallel N) :=
  WithLp.toLp 2 fun b =>
    if b.2.2.2 = defaultTestSubset N then
      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, (asrPsi (b.2.1 i)).ofLp (b.1 i)
    else 0

theorem asrParallelInitB_apply (N : ℕ) (b : ASRBParallel N) :
    (asrParallelInitB N).ofLp b =
      if b.2.2.2 = defaultTestSubset N then
        ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, (asrPsi (b.2.1 i)).ofLp (b.1 i)
      else 0 := rfl

theorem norm_asrParallelInitB (N : ℕ) : ‖asrParallelInitB N‖ = 1 := by
  classical
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
  have hinv : ‖((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹‖ ^ 2 = ((8 : ℝ) ^ N)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (le_of_lt h8pos)]
  have hsq : ‖asrParallelInitB N‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let e : ASRBParallel N ≃
        (TestSubset N × ((Fin N → Bool × Bool) × (Fin N → Bool) × QReg N)) :=
      { toFun := fun ⟨q, x, p, S⟩ => (S, (x, p, q))
        invFun := fun ⟨S, x, p, q⟩ => (q, x, p, S)
        left_inv := fun ⟨_, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (defaultTestSubset N)]
    · rw [Fintype.sum_prod_type]
      have hx : ∀ x : Fin N → Bool × Bool,
          (∑ pq : (Fin N → Bool) × QReg N,
            ‖(asrParallelInitB N).ofLp (e.symm (defaultTestSubset N, (x, pq)))‖ ^ 2) =
          (4 : ℝ)⁻¹ ^ N := by
        intro x
        rw [Fintype.sum_prod_type]
        have hp : ∀ p : Fin N → Bool,
            (∑ q : QReg N, ‖(asrParallelInitB N).ofLp
              (e.symm (defaultTestSubset N, (x, p, q)))‖ ^ 2) = ((8 : ℝ) ^ N)⁻¹ := by
          intro p
          have hq : ∀ q : QReg N,
              ‖(asrParallelInitB N).ofLp (e.symm (defaultTestSubset N, (x, p, q)))‖ ^ 2 =
              ((8 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 := by
            intro q
            simp only [e, Equiv.coe_fn_symm_mk, asrParallelInitB_apply, ite_true,
              norm_mul, mul_pow, hinv, prodKet_apply]
          simp_rw [hq, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_prodKet_sq]
          simp [norm_asrPsi]
        simp_rw [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
        rw [show (8 : ℝ) ^ N = (2 : ℝ) ^ N * (4 : ℝ) ^ N by rw [← mul_pow]; norm_num]
        push_cast
        have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
        have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
        rw [inv_pow]
        field_simp
      simp_rw [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have h4 : (4 : ℝ) ^ N ≠ 0 := by positivity
      rw [inv_pow, mul_inv_cancel₀ h4]
    · intro S _ hne
      refine Finset.sum_eq_zero fun xpq _ => ?_
      simp [e, asrParallelInitB_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  nlinarith [norm_nonneg (asrParallelInitB N)]

/-- Bob's Round-0 permutation in parallel Protocol 4: swaps `b.1` into `m.1`. -/
@[expose, simps] def asrParallelBobEquiv0 (N : ℕ) :
    ASRMsgParallel N × ASRBParallel N ≃ ASRMsgParallel N × ASRBParallel N where
  toFun mb := ((mb.2.1, mb.1.2), (mb.1.1, mb.2.2))
  invFun mb := ((mb.2.1, mb.1.2), (mb.1.1, mb.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- Alice's Round-1 permutation in parallel Protocol 4: swaps `a.1 ↔ m.1` and sends **only `S`**
into `m.2.1`. -/
@[expose, simps] def asrParallelAliceEquiv1 (N : ℕ) :
    ASRAParallel N × ASRMsgParallel N ≃ ASRAParallel N × ASRMsgParallel N where
  toFun am :=
    ((am.2.1, am.1.2), (am.1.1, Equiv.swap (defaultTestSubset N) am.1.2.1 am.2.2.1, am.2.2.2))
  invFun am :=
    ((am.2.1, am.1.2), (am.1.1, Equiv.swap (defaultTestSubset N) am.1.2.1 am.2.2.1, am.2.2.2))
  left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => by simp
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => by simp

/-- Componentwise XOR on `UntestedIdx N → Bool`. -/
@[expose] def xorUntested {N : ℕ} (a b : UntestedIdx N → Bool) : UntestedIdx N → Bool :=
  fun r => xor (a r) (b r)

theorem xorUntested_apply {N : ℕ} (a b : UntestedIdx N → Bool) (r : UntestedIdx N) :
    xorUntested a b r = xor (a r) (b r) := rfl

theorem xorUntested_self_cancel {N : ℕ} (a b : UntestedIdx N → Bool) :
    xorUntested (xorUntested a b) b = a := by
  funext r; simp [xorUntested]

/-- Bob's Round-1 permutation in parallel Protocol 4: copies `S = m.2.1` into `b.2.2.2`, XORs
`x_S` into `m.2.2.1`, and XORs `p_{Sᶜ}` (`fun r => p (untestedIndex S r)`) into `m.2.2.2`. -/
@[expose, simps] noncomputable def asrParallelBobEquiv1 (N : ℕ) :
    ASRMsgParallel N × ASRBParallel N ≃ ASRMsgParallel N × ASRBParallel N where
  toFun mb :=
    let S := mb.1.2.1
    let xS : TestAnn N := fun k => mb.2.2.1 (testedIndex S k)
    let pRest : UntestedIdx N → Bool := fun r => mb.2.2.2.1 (untestedIndex S r)
    ((mb.1.1, S, (xorTestAnn mb.1.2.2.1 xS, xorUntested mb.1.2.2.2 pRest)),
      (mb.2.1, mb.2.2.1, mb.2.2.2.1, Equiv.swap (defaultTestSubset N) S mb.2.2.2.2))
  invFun mb :=
    let S := mb.1.2.1
    let xS : TestAnn N := fun k => mb.2.2.1 (testedIndex S k)
    let pRest : UntestedIdx N → Bool := fun r => mb.2.2.2.1 (untestedIndex S r)
    ((mb.1.1, S, (xorTestAnn mb.1.2.2.1 xS, xorUntested mb.1.2.2.2 pRest)),
      (mb.2.1, mb.2.2.1, mb.2.2.2.1, Equiv.swap (defaultTestSubset N) S mb.2.2.2.2))
  left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => by
    simp [xorTestAnn_self_cancel, xorUntested_self_cancel]
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => by
    simp [xorTestAnn_self_cancel, xorUntested_self_cancel]

/-- Alice's Round-2 permutation in parallel Protocol 4: swaps `a.2.2` and `m.2.2`. -/
@[expose, simps] def asrParallelAliceEquiv2 (N : ℕ) :
    ASRAParallel N × ASRMsgParallel N ≃ ASRAParallel N × ASRMsgParallel N where
  toFun am := ((am.1.1, am.1.2.1, am.2.2.2), (am.2.1, am.2.2.1, am.1.2.2))
  invFun am := ((am.1.1, am.1.2.1, am.2.2.2), (am.2.1, am.2.2.1, am.1.2.2))
  left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl

/-- Pass-test and per-site ROT measurement operator for parallel Protocol 4 when tests on `S`
pass and Alice outputs `g : UntestedIdx N → Option Bool`. -/
@[expose] noncomputable def asrParallelPassEffect {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (g : UntestedIdx N → Option Bool) :
    Matrix (QReg N) (QReg N) ℂ :=
  tensorMat fun i =>
    match (splitTestEquiv S).symm i with
    | Sum.inl k => pureState (asrPsi (xS k))
    | Sum.inr r => asrSiteEffect (pRest r) (g r)

theorem asrParallelPassEffect_eq {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (g : UntestedIdx N → Option Bool) :
    asrParallelPassEffect S xS pRest g =
      tensorMat fun i =>
        match (splitTestEquiv S).symm i with
        | Sum.inl k => pureState (asrPsi (xS k))
        | Sum.inr r => asrSiteEffect (pRest r) (g r) := rfl

theorem asrParallelPassEffect_posSemidef {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (g : UntestedIdx N → Option Bool) :
    (asrParallelPassEffect S xS pRest g).PosSemidef := by
  refine tensorMat_posSemidef fun i => ?_
  cases (splitTestEquiv S).symm i with
  | inl k => exact posSemidef_pureState _
  | inr r => exact asrSiteEffect_posSemidef (pRest r) (g r)

theorem asrParallelPassEffect_apply {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (g : UntestedIdx N → Option Bool) (q₁ q₂ : QReg N) :
    asrParallelPassEffect S xS pRest g q₁ q₂ =
      (∏ k : Fin (Nat.sqrt N),
        pureState (asrPsi (xS k)) (q₁ (testedIndex S k)) (q₂ (testedIndex S k))) *
      (∏ r : UntestedIdx N,
        asrSiteEffect (pRest r) (g r) (q₁ (untestedIndex S r)) (q₂ (untestedIndex S r))) := by
  dsimp only [asrParallelPassEffect]
  rw [tensorMat_apply, prod_fin_splitTest S]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [splitTestEquiv_symm_tested]
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [splitTestEquiv_symm_untested]

theorem asrTestPassProj_apply {N : ℕ} (S : TestSubset N) (xS : TestAnn N) (q₁ q₂ : QReg N) :
    asrTestPassProj S xS q₁ q₂ =
      (∏ k : Fin (Nat.sqrt N),
        pureState (asrPsi (xS k)) (q₁ (testedIndex S k)) (q₂ (testedIndex S k))) *
      (∏ r : UntestedIdx N,
        if q₁ (untestedIndex S r) = q₂ (untestedIndex S r) then (1 : ℂ) else 0) := by
  rw [asrTestPassProj_eq, tensorMat_apply, prod_fin_splitTest S]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hk := testedIndex_mem S k
    simp only [hk, ↓reduceDIte]
    have hiso : (S.1.orderIsoOfFin S.2).symm ⟨testedIndex S k, hk⟩ = k := by
      apply (S.1.orderIsoOfFin S.2).injective
      rw [(S.1.orderIsoOfFin S.2).apply_symm_apply]
      rfl
    rw [hiso]
  · refine Finset.prod_congr rfl fun r _ => ?_
    simp only [untestedIndex_notMem S r, ↓reduceDIte, Matrix.one_apply]

theorem asrParallelPassEffect_sum {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) :
    ∑ g : UntestedIdx N → Option Bool, asrParallelPassEffect S xS pRest g =
      asrTestPassProj S xS := by
  classical
  ext q₁ q₂
  simp only [Matrix.sum_apply, asrParallelPassEffect_apply, asrTestPassProj_apply, ← Finset.mul_sum]
  congr 1
  have hps :
      (∑ g : UntestedIdx N → Option Bool,
        ∏ r : UntestedIdx N,
          asrSiteEffect (pRest r) (g r) (q₁ (untestedIndex S r)) (q₂ (untestedIndex S r))) =
      ∏ r : UntestedIdx N, ∑ o : Option Bool,
        asrSiteEffect (pRest r) o (q₁ (untestedIndex S r)) (q₂ (untestedIndex S r)) :=
    (Fintype.prod_sum (fun r o =>
      asrSiteEffect (pRest r) o (q₁ (untestedIndex S r)) (q₂ (untestedIndex S r)))).symm
  rw [hps]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hs := congrFun (congrFun (asrSiteEffect_sum (pRest r)) (q₁ (untestedIndex S r)))
    (q₂ (untestedIndex S r))
  simpa only [Matrix.sum_apply, Matrix.one_apply] using hs

theorem asrParallelPassEffect_sum_single {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (r₀ : UntestedIdx N) (o : Option Bool) :
    (∑ g : UntestedIdx N → Option Bool, if g r₀ = o then asrParallelPassEffect S xS pRest g
      else 0) =
    asrPassAndSite S r₀ xS (asrSiteEffect (pRest r₀) o) := by
  classical
  let eR : (UntestedIdx N → Option Bool) ≃
      (({ r : UntestedIdx N // r ≠ r₀ } → Option Bool) × Option Bool) :=
    { toFun := fun g => (fun r => g r.1, g r₀)
      invFun := fun p r => if h : r = r₀ then p.2 else p.1 ⟨r, h⟩
      left_inv := fun g => by funext r; by_cases h : r = r₀ <;> simp [h]
      right_inv := fun ⟨f, u⟩ => Prod.ext (funext fun ⟨r, hr⟩ => by simp [hr]) (by simp) }
  ext q₁ q₂
  simp only [Matrix.sum_apply]
  have hitem : ∀ g : UntestedIdx N → Option Bool,
      (if g r₀ = o then asrParallelPassEffect S xS pRest g else 0) q₁ q₂ =
      if g r₀ = o then asrParallelPassEffect S xS pRest g q₁ q₂ else 0 := fun g => by
    split_ifs <;> rfl
  simp_rw [hitem]
  rw [← Equiv.sum_comp eR.symm, Fintype.sum_prod_type]
  have hr₀ : ∀ (f : { r : UntestedIdx N // r ≠ r₀ } → Option Bool),
      (∑ u : Option Bool, if (eR.symm (f, u)) r₀ = o then
          asrParallelPassEffect S xS pRest (eR.symm (f, u)) q₁ q₂ else 0) =
      asrParallelPassEffect S xS pRest (eR.symm (f, o)) q₁ q₂ := by
    intro f
    rw [Finset.sum_eq_single o]
    · simp [eR]
    · intro u _ hne; simp [eR, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hr₀, asrParallelPassEffect_apply, ← Finset.mul_sum]
  have hprod : ∀ f : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
      (∏ r : UntestedIdx N, asrSiteEffect (pRest r) (eR.symm (f, o) r)
        (q₁ (untestedIndex S r)) (q₂ (untestedIndex S r))) =
      asrSiteEffect (pRest r₀) o (q₁ (untestedIndex S r₀)) (q₂ (untestedIndex S r₀)) *
        ∏ r : { r : UntestedIdx N // r ≠ r₀ },
          asrSiteEffect (pRest r.1) (f r)
            (q₁ (untestedIndex S r.1)) (q₂ (untestedIndex S r.1)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have h0 : eR.symm (f, o) r₀ = o := by simp [eR]
    rw [h0]
    congr 1
    let emb : { r : UntestedIdx N // r ≠ r₀ } ≃ { r : UntestedIdx N // r ∈ Finset.univ.erase r₀ } :=
      { toFun := fun ⟨r, hr⟩ => ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
        invFun := fun ⟨r, hr⟩ => ⟨r, (Finset.mem_erase.mp hr).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Finset.prod_attach (Finset.univ.erase r₀), ← Equiv.prod_comp emb.symm]
    refine Finset.prod_congr rfl fun ⟨r, hr⟩ _ => ?_
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    simp [emb, eR, hne]
  simp_rw [hprod, ← Finset.mul_sum]
  have hsum_rest :
      (∑ f : { r : UntestedIdx N // r ≠ r₀ } → Option Bool,
        ∏ r : { r : UntestedIdx N // r ≠ r₀ },
          asrSiteEffect (pRest r.1) (f r)
            (q₁ (untestedIndex S r.1)) (q₂ (untestedIndex S r.1))) =
      ∏ r : { r : UntestedIdx N // r ≠ r₀ },
        if q₁ (untestedIndex S r.1) = q₂ (untestedIndex S r.1) then (1 : ℂ) else 0 := by
    rw [← Fintype.prod_sum (fun (r : { r : UntestedIdx N // r ≠ r₀ }) u =>
      asrSiteEffect (pRest r.1) u (q₁ (untestedIndex S r.1)) (q₂ (untestedIndex S r.1)))]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hs := congrFun (congrFun (asrSiteEffect_sum (pRest r.1))
      (q₁ (untestedIndex S r.1))) (q₂ (untestedIndex S r.1))
    simpa only [Matrix.sum_apply, Matrix.one_apply] using hs
  rw [hsum_rest]
  rw [asrPassAndSite_eq, tensorMat_apply, prod_fin_splitTest S]
  have hS_part :
      (∏ k : Fin (Nat.sqrt N),
        pureState (asrPsi (xS k)) (q₁ (testedIndex S k)) (q₂ (testedIndex S k))) =
      ∏ k : Fin (Nat.sqrt N),
        (if h : testedIndex S k ∈ S.1 then
          pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨testedIndex S k, h⟩)))
        else if testedIndex S k = untestedIndex S r₀ then asrSiteEffect (pRest r₀) o
        else 1) (q₁ (testedIndex S k)) (q₂ (testedIndex S k)) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk := testedIndex_mem S k
    simp only [hk, ↓reduceDIte]
    have hiso : (S.1.orderIsoOfFin S.2).symm ⟨testedIndex S k, hk⟩ = k := by
      apply (S.1.orderIsoOfFin S.2).injective
      rw [(S.1.orderIsoOfFin S.2).apply_symm_apply]; rfl
    rw [hiso]
  have hC_part :
      asrSiteEffect (pRest r₀) o (q₁ (untestedIndex S r₀)) (q₂ (untestedIndex S r₀)) *
        (∏ r : { r : UntestedIdx N // r ≠ r₀ },
          if q₁ (untestedIndex S r.1) = q₂ (untestedIndex S r.1) then (1 : ℂ) else 0) =
      ∏ r : UntestedIdx N,
        (if h : untestedIndex S r ∈ S.1 then
          pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨untestedIndex S r, h⟩)))
        else if untestedIndex S r = untestedIndex S r₀ then asrSiteEffect (pRest r₀) o
        else 1) (q₁ (untestedIndex S r)) (q₂ (untestedIndex S r)) := by
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have h0 : untestedIndex S r₀ ∉ S.1 := untestedIndex_notMem S r₀
    simp only [h0, ↓reduceDIte, ↓reduceIte]
    congr 1
    let emb : { r : UntestedIdx N // r ≠ r₀ } ≃ { r : UntestedIdx N // r ∈ Finset.univ.erase r₀ } :=
      { toFun := fun ⟨r, hr⟩ => ⟨r, Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩⟩
        invFun := fun ⟨r, hr⟩ => ⟨r, (Finset.mem_erase.mp hr).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Finset.prod_attach (Finset.univ.erase r₀), ← Equiv.prod_comp emb.symm]
    refine Finset.prod_congr rfl fun ⟨r, hr⟩ _ => ?_
    have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    have hnin : untestedIndex S r ∉ S.1 := untestedIndex_notMem S r
    have hneq : untestedIndex S r ≠ untestedIndex S r₀ :=
      fun heq => hne ((untestedIndex S).injective heq)
    simp only [hnin, hneq, ↓reduceDIte, ↓reduceIte, Matrix.one_apply]
    simp [emb]
  rw [hS_part, ← hC_part]

/-- Per-branch effect on `QReg N` for Alice's final POVM in parallel Protocol 4:
`none` aborts on test failure `1 - P_{S, x_S}`, and `some g` applies `asrParallelPassEffect`. -/
@[expose] noncomputable def asrParallelBranchEffect {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) :
    Option (UntestedIdx N → Option Bool) → Matrix (QReg N) (QReg N) ℂ
  | none => (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj S xS
  | some g => asrParallelPassEffect S xS pRest g

theorem asrParallelBranchEffect_none {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) :
    asrParallelBranchEffect S xS pRest none =
      (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj S xS := rfl

theorem asrParallelBranchEffect_some {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (g : UntestedIdx N → Option Bool) :
    asrParallelBranchEffect S xS pRest (some g) = asrParallelPassEffect S xS pRest g := rfl

theorem asrParallelBranchEffect_posSemidef {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) (oA : Option (UntestedIdx N → Option Bool)) :
    (asrParallelBranchEffect S xS pRest oA).PosSemidef := by
  cases oA with
  | none => exact asrTestPassProj_le_one S xS
  | some g => exact asrParallelPassEffect_posSemidef S xS pRest g

theorem asrParallelBranchEffect_sum {N : ℕ} (S : TestSubset N) (xS : TestAnn N)
    (pRest : UntestedIdx N → Bool) :
    ∑ oA : Option (UntestedIdx N → Option Bool), asrParallelBranchEffect S xS pRest oA = 1 := by
  rw [Fintype.sum_option, asrParallelBranchEffect_none]
  simp only [asrParallelBranchEffect_some, asrParallelPassEffect_sum]
  abel

/-- Alice's final POVM in parallel Protocol 4. -/
@[expose] noncomputable def asrParallelMeasA (N : ℕ) :
    @POVM (Option (UntestedIdx N → Option Bool)) (ASRAParallel N) _ _ (Classical.decEq _) :=
  let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
  { effect := fun oA =>
      let _ : DecidableEq (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))) :=
        Classical.decEq _
      Matrix.of fun a₁ a₂ =>
        if a₁.2 = a₂.2 then asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1 else 0
    posSemidef := fun oA => by
      classical
      let _ : DecidableEq (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))) :=
        Classical.decEq _
      have hblock : (Matrix.of fun a₁ a₂ : ASRAParallel N =>
          if a₁.2 = a₂.2 then
            asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1
          else 0) =
          ∑ c : TestSubset N × (TestAnn N × (UntestedIdx N → Bool)),
            (asrParallelBranchEffect c.1 c.2.1 c.2.2 oA ⊗ₖ pureState (basisKet c)) := by
        ext ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
        simp only [Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
          basisKet_apply]
        by_cases hc : c₁ = c₂
        · subst hc; simp only [ite_true]; symm
          rw [Finset.sum_eq_single c₁]
          · simp
          · intro c _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · simp only [hc, ite_false]; symm
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases h1 : c₁ = c
          · subst h1; simp [Ne.symm hc]
          · simp [h1]
      rw [hblock]
      exact Matrix.posSemidef_sum Finset.univ fun c _ =>
        (asrParallelBranchEffect_posSemidef c.1 c.2.1 c.2.2 oA).kronecker (posSemidef_pureState _)
    sum_effect := by
      classical
      let _ : DecidableEq (TestSubset N × (TestAnn N × (UntestedIdx N → Bool))) :=
        Classical.decEq _
      ext ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
      simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hc : c₁ = c₂
      · subst hc; simp only [ite_true, Prod.mk.injEq, and_true]
        have h := congrFun (congrFun (asrParallelBranchEffect_sum c₁.1 c₁.2.1 c₁.2.2) q₁) q₂
        simpa only [Matrix.sum_apply, Matrix.one_apply] using h
      · have hne : (q₁, c₁) ≠ (q₂, c₂) := fun h => hc (Prod.mk.inj h).2
        simp [hc, hne] }

theorem asrParallelMeasA_effect_apply (N : ℕ)
    (oA : Option (UntestedIdx N → Option Bool)) (a₁ a₂ : ASRAParallel N) :
    (@POVM.effect _ _ _ _ (Classical.decEq _) (asrParallelMeasA N) oA) a₁ a₂ =
      @ite ℂ (a₁.2 = a₂.2) (Classical.decEq _ a₁.2 a₂.2)
        (asrParallelBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1) 0 := rfl

/-- Bob's honest output measurement in parallel Protocol 4: outputs all `N - ⌊√N⌋` ROT data bits
`y r = selectBit (x (untestedIndex S r)) (p (untestedIndex S r))`. -/
@[expose] noncomputable def asrParallelMeasB (N : ℕ) :
    @POVM (UntestedIdx N → Bool) (ASRBParallel N) _ _ (Classical.decEq _) :=
  let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
  (POVM.basis (ι := ASRBParallel N)).map fun b r =>
    selectBit (b.2.1 (untestedIndex b.2.2.2 r)) (b.2.2.1 (untestedIndex b.2.2.2 r))

theorem asrParallelMeasB_eq (N : ℕ) :
    let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
    asrParallelMeasB N = (POVM.basis (ι := ASRBParallel N)).map fun b r =>
      selectBit (b.2.1 (untestedIndex b.2.2.2 r)) (b.2.2.1 (untestedIndex b.2.2.2 r)) := rfl

/-- Protocol 4 (`protocol:ROTFrom12ASR`, `main.tex:458-495`) in its literal parallel formulation,
producing `N - ⌊√N⌋` parallel Rabin oblivious transfer instances for any `N : ℕ`. -/
@[expose] noncomputable def protocolASRParallel (N : ℕ) :
    TwoPartyProtocol (Option (UntestedIdx N → Option Bool)) (UntestedIdx N → Bool) where
  A := ASRAParallel N
  M := ASRMsgParallel N
  B := ASRBParallel N
  decEqA := Classical.decEq _
  decEqM := Classical.decEq _
  decEqB := Classical.decEq _
  rounds := 3
  initA := asrParallelInitA N
  initM := @basisKet (ASRMsgParallel N) (Classical.decEq _) (defaultASRMsgParallel N)
  initB := asrParallelInitB N
  initA_norm := norm_asrParallelInitA N
  initM_norm := @norm_basisKet (ASRMsgParallel N) _ (Classical.decEq _) _
  initB_norm := norm_asrParallelInitB N
  unitaryA := fun r =>
    let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
    let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
    if r = 0 then 1
    else if r = 1 then permUnitary (asrParallelAliceEquiv1 N)
    else permUnitary (asrParallelAliceEquiv2 N)
  unitaryB := fun r =>
    let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
    let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
    if r = 0 then permUnitary (asrParallelBobEquiv0 N)
    else if r = 1 then permUnitary (asrParallelBobEquiv1 N)
    else 1
  unitaryA_mem := fun r => by
    let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
    let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
    by_cases h0 : r = 0
    · simp only [h0, ite_true]; exact one_mem _
    · by_cases h1 : r = 1
      · subst h1; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
        exact permUnitary_mem_unitaryGroup (asrParallelAliceEquiv1 N)
      · simp only [h0, h1, ite_false]
        exact permUnitary_mem_unitaryGroup (asrParallelAliceEquiv2 N)
  unitaryB_mem := fun r => by
    let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
    let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
    by_cases h0 : r = 0
    · simp only [h0, ite_true]
      exact permUnitary_mem_unitaryGroup (asrParallelBobEquiv0 N)
    · by_cases h1 : r = 1
      · subst h1; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
        exact permUnitary_mem_unitaryGroup (asrParallelBobEquiv1 N)
      · simp only [h0, h1, ite_false]; exact one_mem _
  measA := asrParallelMeasA N
  measB := asrParallelMeasB N

theorem protocolASRParallel_rounds (N : ℕ) : (protocolASRParallel N).rounds = 3 := rfl

theorem protocolASRParallel_initA (N : ℕ) :
    (protocolASRParallel N).initA = asrParallelInitA N := rfl

theorem protocolASRParallel_initM (N : ℕ) :
    (protocolASRParallel N).initM =
      @basisKet (ASRMsgParallel N) (Classical.decEq _) (defaultASRMsgParallel N) := rfl

theorem protocolASRParallel_initB (N : ℕ) :
    (protocolASRParallel N).initB = asrParallelInitB N := rfl

theorem protocolASRParallel_unitaryA (N : ℕ) (r : Fin 3) :
    (protocolASRParallel N).unitaryA r =
      let _ : DecidableEq (ASRAParallel N) := Classical.decEq _
      let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
      if r = 0 then 1
      else if r = 1 then permUnitary (asrParallelAliceEquiv1 N)
      else permUnitary (asrParallelAliceEquiv2 N) := rfl

theorem protocolASRParallel_unitaryB (N : ℕ) (r : Fin 3) :
    (protocolASRParallel N).unitaryB r =
      let _ : DecidableEq (ASRMsgParallel N) := Classical.decEq _
      let _ : DecidableEq (ASRBParallel N) := Classical.decEq _
      if r = 0 then permUnitary (asrParallelBobEquiv0 N)
      else if r = 1 then permUnitary (asrParallelBobEquiv1 N)
      else 1 := rfl

theorem protocolASRParallel_measA (N : ℕ) :
    (protocolASRParallel N).measA = asrParallelMeasA N := rfl

theorem protocolASRParallel_measB (N : ℕ) :
    (protocolASRParallel N).measB = asrParallelMeasB N := rfl

end Papers.arxiv_2507_04015
