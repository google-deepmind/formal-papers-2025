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

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Matrix.Order

/-!
# Quantum Two-Party Protocols, Rabin OT, 1-out-of-2 OT, and Coin Flipping

Formalizes the finite-dimensional two-party quantum interactive protocol model and the
cryptographic task definitions and baseline bounds from Erika Andersson, Akshay Bansal,
James T. Peat, Jamie Sikora, and Jiawei Wu, *"Quantum protocols for Rabin oblivious transfer"*
(`arXiv:2507.04015`):

* `TwoPartyProtocol`: finite-round purified two-party quantum protocol with private registers
  `A`, `B`, shared message register `M`, alternating unitaries `U_A`, `U_B`, and final POVMs,
  together with partial-trace pairing identities such as `trace_one_kronecker_mul`.
* `CheatingAlice`, `CheatingBob`: general quantum cheating strategies with arbitrary finite
  ancilla space, alternating unitaries, and final POVM (with `ofFintype` transfer from any
  finite type).
* Definition 1.1 (`main.tex:141-180`): Rabin oblivious transfer (`IsROTComplete`,
  `rotAliceCheatingProb`, `rotBobCheatingProb`, `rotGammaA`, `rotGammaB`, `rotGamma`),
  including `P_A^* ≥ 3/4`, `P_B^* ≥ 1/2`, and `1 ≤ γ ≤ 2`.
* Definition A.1 (`main.tex:623-646`): 1-out-of-2 oblivious transfer (`IsOT12Complete`,
  `ot12AliceCheatingProb`, `ot12BobCheatingProb`), including `P_A^{OT} ≥ 1/2` and `P_B^{OT} ≥ 1/2`.
* Definition A.2 (`main.tex:652-669`): Strong and unbalanced weak coin flipping
  (`IsCFComplete`, `IsBalancedCFComplete`, `cfAliceCheatingProb`, `cfBobCheatingProb`),
  including `P_{A,d} ≥ 1/2` and `P_{B,d} ≥ 1/2`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section ProtocolPrimitives

private lemma reindex_one_eq {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    (1 : Matrix ι ι ℂ).reindex e e = 1 := by
  ext i j
  simp [Matrix.one_apply]

private lemma reindex_mul_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (U V : Matrix ι ι ℂ) :
    (U * V).reindex e e = U.reindex e e * V.reindex e e := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).symm

/-- Apply a matrix to a vector in `EuclideanSpace ℂ ι`. -/
@[expose] noncomputable def applyMat {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (U *ᵥ ψ.ofLp)

theorem applyMat_apply {ι : Type*} [Fintype ι] (U : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (applyMat U ψ).ofLp i = (U *ᵥ ψ.ofLp) i :=
  rfl

/-- Lift Alice's unitary on `A × M` to act on `A × (M × B)` as `U ⊗ I_B` via associativity. -/
@[expose] noncomputable def liftA {A M B : Type} [DecidableEq B] (U : Matrix (A × M) (A × M) ℂ) :
    Matrix (A × (M × B)) (A × (M × B)) ℂ :=
  (U ⊗ₖ (1 : Matrix B B ℂ)).reindex (Equiv.prodAssoc A M B) (Equiv.prodAssoc A M B)

/-- Lift Bob's unitary on `M × B` to act on `A × (M × B)` as `I_A ⊗ U`. -/
@[expose] noncomputable def liftB {A M B : Type} [DecidableEq A] (U : Matrix (M × B) (M × B) ℂ) :
    Matrix (A × (M × B)) (A × (M × B)) ℂ :=
  (1 : Matrix A A ℂ) ⊗ₖ U

theorem liftA_apply {A M B : Type} [DecidableEq B] (U : Matrix (A × M) (A × M) ℂ)
    (x y : A × (M × B)) :
    liftA U x y = if x.2.2 = y.2.2 then U (x.1, x.2.1) (y.1, y.2.1) else 0 := by
  simp only [liftA, reindex_apply, submatrix_apply, Equiv.prodAssoc_symm_apply, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]

theorem liftB_apply {A M B : Type} [DecidableEq A] (U : Matrix (M × B) (M × B) ℂ)
    (x y : A × (M × B)) :
    liftB U x y = if x.1 = y.1 then U x.2 y.2 else 0 := by
  simp only [liftB, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]

theorem liftA_mem_unitaryGroup {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype B] [DecidableEq B] {U : Matrix (A × M) (A × M) ℂ}
    (hU : U ∈ unitaryGroup (A × M) ℂ) :
    liftA (B := B) U ∈ unitaryGroup (A × (M × B)) ℂ := by
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  unfold liftA
  rw [conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one,
    ← reindex_mul_eq, ← mul_kronecker_mul, hUU, Matrix.one_mul, one_kronecker_one, reindex_one_eq]

theorem liftB_mem_unitaryGroup {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [DecidableEq M] [Fintype B] [DecidableEq B] {U : Matrix (M × B) (M × B) ℂ}
    (hU : U ∈ unitaryGroup (M × B) ℂ) :
    liftB (A := A) U ∈ unitaryGroup (A × (M × B)) ℂ := by
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  unfold liftB
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, hUU, one_kronecker_one]

theorem norm_applyMat {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ‖applyMat U ψ‖ = ‖ψ‖ :=
  (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU ψ

theorem applyMat_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    applyMat (1 : Matrix ι ι ℂ) ψ = ψ := by
  ext i
  simp [applyMat]

theorem applyMat_mul {ι : Type*} [Fintype ι] (U V : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    applyMat (U * V) ψ = applyMat U (applyMat V ψ) := by
  ext i
  simp [applyMat, Matrix.mulVec_mulVec]

theorem liftA_one {A M B : Type} [DecidableEq A] [DecidableEq M] [DecidableEq B] :
    liftA (A := A) (M := M) (B := B) 1 = 1 := by
  unfold liftA
  rw [one_kronecker_one, reindex_one_eq]

theorem liftB_one {A M B : Type} [DecidableEq A] [DecidableEq M] [DecidableEq B] :
    liftB (A := A) (M := M) (B := B) 1 = 1 := by
  unfold liftB
  rw [one_kronecker_one]

theorem liftA_mul {A M B : Type} [Fintype A] [Fintype M] [Fintype B] [DecidableEq B]
    (U V : Matrix (A × M) (A × M) ℂ) :
    liftA (B := B) (U * V) = liftA U * liftA V := by
  unfold liftA
  rw [← reindex_mul_eq, ← mul_kronecker_mul, Matrix.mul_one]

theorem liftB_mul {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M] [Fintype B]
    (U V : Matrix (M × B) (M × B) ℂ) :
    liftB (A := A) (U * V) = liftB U * liftB V := by
  unfold liftB
  rw [← mul_kronecker_mul, Matrix.mul_one]

theorem liftA_conjTranspose {A M B : Type} [DecidableEq B] (U : Matrix (A × M) (A × M) ℂ) :
    (liftA (B := B) U)ᴴ = liftA Uᴴ := by
  unfold liftA
  rw [conjTranspose_reindex, conjTranspose_kronecker, conjTranspose_one]

theorem liftB_conjTranspose {A M B : Type} [DecidableEq A] (U : Matrix (M × B) (M × B) ℂ) :
    (liftB (A := A) U)ᴴ = liftB Uᴴ := by
  unfold liftB
  rw [conjTranspose_kronecker, conjTranspose_one]

/-- Run `r` alternating rounds of Alice unitaries `uA` and Bob unitaries `uB` starting from `ψ`. -/
noncomputable def runRounds {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] [DecidableEq B] :
    (r : ℕ) →
    (Fin r → Matrix (A × M) (A × M) ℂ) →
    (Fin r → Matrix (M × B) (M × B) ℂ) →
    EuclideanSpace ℂ (A × (M × B)) →
    EuclideanSpace ℂ (A × (M × B))
  | 0, _, _, ψ => ψ
  | r + 1, uA, uB, ψ =>
    let ψ' := runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ
    applyMat (liftB (uB (Fin.last r))) (applyMat (liftA (uA (Fin.last r))) ψ')

@[simp] theorem runRounds_zero {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] [DecidableEq B] (uA : Fin 0 → Matrix (A × M) (A × M) ℂ)
    (uB : Fin 0 → Matrix (M × B) (M × B) ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) :
    runRounds 0 uA uB ψ = ψ := by
  rfl

theorem runRounds_succ {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] [DecidableEq B] (r : ℕ) (uA : Fin (r + 1) → Matrix (A × M) (A × M) ℂ)
    (uB : Fin (r + 1) → Matrix (M × B) (M × B) ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) :
    runRounds (r + 1) uA uB ψ =
      applyMat (liftB (uB (Fin.last r)))
        (applyMat (liftA (uA (Fin.last r)))
          (runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ)) := by
  rfl

theorem norm_runRounds {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
    [Fintype B] [DecidableEq B] :
    ∀ (r : ℕ) (uA : Fin r → Matrix (A × M) (A × M) ℂ)
      (uB : Fin r → Matrix (M × B) (M × B) ℂ)
      (_ : ∀ i, uA i ∈ unitaryGroup (A × M) ℂ)
      (_ : ∀ i, uB i ∈ unitaryGroup (M × B) ℂ)
      (ψ : EuclideanSpace ℂ (A × (M × B))),
      ‖runRounds r uA uB ψ‖ = ‖ψ‖
  | 0, _, _, _, _, _ => rfl
  | r + 1, uA, uB, huA, huB, ψ => by
    rw [runRounds_succ, norm_applyMat (liftB_mem_unitaryGroup (huB _)),
      norm_applyMat (liftA_mem_unitaryGroup (huA _))]
    exact norm_runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc)
      (fun i => huA i.castSucc) (fun i => huB i.castSucc) ψ

variable {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
  [Fintype B] [DecidableEq B]

/-- Joint POVM on `A × (M × B)` where Alice measures `A` with `M_A`, Bob measures `B` with `M_B`,
and the message register `M` is traced out. -/
noncomputable def jointPOVM {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B) :
    POVM (OutA × OutB) (A × (M × B)) where
  effect ab := measA.effect ab.1 ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect ab.2)
  posSemidef ab :=
    (measA.posSemidef ab.1).kronecker (PosSemidef.one.kronecker (measB.posSemidef ab.2))
  sum_effect := by
    have h1 : ∑ ab : OutA × OutB,
        measA.effect ab.1 ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect ab.2) =
        (∑ a, measA.effect a) ⊗ₖ ∑ b, ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b) := by
      ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
      simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    have h2 : ∑ b : OutB, ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b) =
        (1 : Matrix M M ℂ) ⊗ₖ ∑ b, measB.effect b := by
      ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
      simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
    rw [h1, h2, measA.sum_effect, measB.sum_effect, one_kronecker_one, one_kronecker_one]

@[simp] theorem jointPOVM_effect {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B) (ab : OutA × OutB) :
    (jointPOVM (M := M) measA measB).effect ab =
      measA.effect ab.1 ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect ab.2) := by
  rfl

/-- Joint outcome probability when Alice measures `measA` on `A` and Bob measures `measB` on `B`
in tripartite state `ψ ∈ ℂ^(A × (M × B))`. -/
noncomputable def jointProb {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) (b : OutB) : ℝ :=
  (jointPOVM (M := M) measA measB).prob ψ (a, b)

theorem jointProb_nonneg {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) (b : OutB) :
    0 ≤ jointProb measA measB ψ a b :=
  (jointPOVM (M := M) measA measB).prob_nonneg ψ (a, b)

theorem sum_jointProb {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) :
    ∑ a : OutA, ∑ b : OutB, jointProb measA measB ψ a b = ‖ψ‖ ^ 2 := by
  rw [← Fintype.sum_prod_type']
  exact (jointPOVM (M := M) measA measB).sum_prob ψ

theorem jointProb_eq_densityProb {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) (b : OutB) :
    jointProb measA measB ψ a b =
      (jointPOVM (M := M) measA measB).densityProb (pureState ψ) (a, b) :=
  (POVM.densityProb_pureState _ ψ (a, b)).symm

theorem partialTraceLeft_one_kronecker_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : Matrix κ κ ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (((1 : Matrix ι ι ℂ) ⊗ₖ E) * X) = E * partialTraceLeft X := by
  ext j k
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  have hinner : ∀ a : ι,
      (∑ x : ι, ∑ y : κ, if a = x then E j y * X (x, y) (a, k) else 0) =
      ∑ y : κ, E j y * X (a, y) (a, k) := by
    intro a
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [Finset.sum_ite_eq]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum Finset.univ _ _).symm

theorem trace_one_kronecker_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (E : Matrix κ κ ℂ) (X : Matrix (ι × κ) (ι × κ) ℂ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ E) * X).trace = (E * partialTraceLeft X).trace := by
  rw [← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul]

theorem sum_jointProb_left {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (b : OutB) :
    ∑ a : OutA, jointProb measA measB ψ a b =
      ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b |> fun E =>
        (E * partialTraceLeft (pureState ψ)).trace.re) := by
  simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
  have hsum : ∑ a : OutA, measA.effect a ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b) =
      (∑ a : OutA, measA.effect a) ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b) := by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]
  rw [hsum, measA.sum_effect, trace_one_kronecker_mul]

theorem sum_jointProb_right {OutA OutB : Type*} [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) :
    ∑ b : OutB, jointProb measA measB ψ a b =
      (measA.effect a * partialTraceRight (pureState ψ)).trace.re := by
  simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
  have hsum : ∑ b : OutB, measA.effect a ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ measB.effect b) =
      measA.effect a ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ ∑ b : OutB, measB.effect b) := by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  rw [hsum, measB.sum_effect, one_kronecker_one, trace_kronecker_one_mul]

end ProtocolPrimitives

section TwoPartyProtocolDefs

/-- A finite-round purified two-party quantum protocol between Alice and Bob with classical output
types `OutA` and `OutB`. Alice and Bob start in pure product state
`|initA⟩ ⊗ |initM⟩ ⊗ |initB⟩`, alternate local unitaries `unitaryA r` on `A × M` and
`unitaryB r` on `M × B` for `r = 0, ..., rounds - 1`, and finish with POVMs `measA` on `A` and
`measB` on `B`. -/
structure TwoPartyProtocol (OutA OutB : Type) [Fintype OutA] [Fintype OutB] where
  /-- Number of alternating Alice-then-Bob communication rounds. -/
  rounds : ℕ
  /-- Basis index type of Alice's private Hilbert space. -/
  A : Type
  /-- Finiteness of Alice's private basis `A`. -/
  [fintypeA : Fintype A]
  /-- Decidable equality on Alice's private basis `A`. -/
  [decEqA : DecidableEq A]
  /-- Basis index type of the shared message register. -/
  M : Type
  /-- Finiteness of the message register basis `M`. -/
  [fintypeM : Fintype M]
  /-- Decidable equality on the message register basis `M`. -/
  [decEqM : DecidableEq M]
  /-- Basis index type of Bob's private Hilbert space. -/
  B : Type
  /-- Finiteness of Bob's private basis `B`. -/
  [fintypeB : Fintype B]
  /-- Decidable equality on Bob's private basis `B`. -/
  [decEqB : DecidableEq B]
  /-- Alice's initial pure unit state. -/
  initA : EuclideanSpace ℂ A
  initA_norm : ‖initA‖ = 1
  /-- Initial pure unit state of the message register. -/
  initM : EuclideanSpace ℂ M
  initM_norm : ‖initM‖ = 1
  /-- Bob's initial pure unit state. -/
  initB : EuclideanSpace ℂ B
  initB_norm : ‖initB‖ = 1
  /-- Alice's round-`r` unitary on `A × M`. -/
  unitaryA : Fin rounds → Matrix (A × M) (A × M) ℂ
  unitaryA_mem : ∀ r, unitaryA r ∈ unitaryGroup (A × M) ℂ
  /-- Bob's round-`r` unitary on `M × B`. -/
  unitaryB : Fin rounds → Matrix (M × B) (M × B) ℂ
  unitaryB_mem : ∀ r, unitaryB r ∈ unitaryGroup (M × B) ℂ
  /-- Alice's final POVM on her private register `A`. -/
  measA : POVM OutA A
  /-- Bob's final POVM on his private register `B`. -/
  measB : POVM OutB B

instance {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) : Fintype P.A := P.fintypeA

instance {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) : DecidableEq P.A := P.decEqA

instance {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) : Fintype P.M := P.fintypeM

instance {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) : DecidableEq P.M := P.decEqM

instance {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) : Fintype P.B := P.fintypeB

instance {OutA OutB : Type} [Fintype OutA] [Fintype OutB]
    (P : TwoPartyProtocol OutA OutB) : DecidableEq P.B := P.decEqB

variable {OutA OutB : Type} [Fintype OutA] [Fintype OutB]

/-- Initial global pure state `|initA⟩ ⊗ |initM⟩ ⊗ |initB⟩` of `P`. -/
noncomputable def TwoPartyProtocol.initState (P : TwoPartyProtocol OutA OutB) :
    EuclideanSpace ℂ (P.A × (P.M × P.B)) :=
  prodState P.initA (prodState P.initM P.initB)

theorem TwoPartyProtocol.initState_eq (P : TwoPartyProtocol OutA OutB) :
    P.initState = prodState P.initA (prodState P.initM P.initB) := by rfl

theorem TwoPartyProtocol.norm_initState (P : TwoPartyProtocol OutA OutB) :
    ‖P.initState‖ = 1 := by
  rw [initState, norm_prodState, norm_prodState, P.initA_norm, P.initM_norm, P.initB_norm]
  ring

/-- Final global pure state after honest execution of `P`. -/
noncomputable def TwoPartyProtocol.finalState (P : TwoPartyProtocol OutA OutB) :
    EuclideanSpace ℂ (P.A × (P.M × P.B)) :=
  runRounds P.rounds P.unitaryA P.unitaryB P.initState

theorem TwoPartyProtocol.finalState_eq (P : TwoPartyProtocol OutA OutB) :
    P.finalState = runRounds P.rounds P.unitaryA P.unitaryB P.initState := by rfl

theorem TwoPartyProtocol.norm_finalState (P : TwoPartyProtocol OutA OutB) :
    ‖P.finalState‖ = 1 := by
  rw [finalState, norm_runRounds P.rounds _ _ P.unitaryA_mem P.unitaryB_mem, P.norm_initState]

/-- Joint outcome probability `(a, b)` when both Alice and Bob execute `P` honestly. -/
noncomputable def TwoPartyProtocol.honestProb (P : TwoPartyProtocol OutA OutB)
    (a : OutA) (b : OutB) : ℝ :=
  jointProb (M := P.M) P.measA P.measB P.finalState a b

theorem TwoPartyProtocol.honestProb_eq (P : TwoPartyProtocol OutA OutB) (a : OutA) (b : OutB) :
    P.honestProb a b = jointProb (M := P.M) P.measA P.measB P.finalState a b := by
  rfl

theorem TwoPartyProtocol.honestProb_nonneg (P : TwoPartyProtocol OutA OutB)
    (a : OutA) (b : OutB) : 0 ≤ P.honestProb a b :=
  jointProb_nonneg (M := P.M) P.measA P.measB P.finalState a b

theorem TwoPartyProtocol.sum_honestProb (P : TwoPartyProtocol OutA OutB) :
    ∑ a : OutA, ∑ b : OutB, P.honestProb a b = 1 := by
  simp_rw [honestProb]
  rw [sum_jointProb, P.norm_finalState, one_pow]

/-- A cheating strategy for dishonest Alice against honest Bob in `P`, outputting in `OutA'`,
using finite-dimensional ancilla space `Fin (ancDim + 1)`. -/
structure CheatingAlice (P : TwoPartyProtocol OutA OutB) (OutA' : Type) [Fintype OutA'] where
  /-- Dimension parameter `d` giving ancilla register `Fin (d + 1)`. -/
  ancDim : ℕ
  /-- Dishonest Alice's initial pure unit state. -/
  initA : EuclideanSpace ℂ (Fin (ancDim + 1))
  initA_norm : ‖initA‖ = 1
  /-- Dishonest Alice's round-`r` unitary on `Fin (ancDim + 1) × P.M`. -/
  unitaryA : Fin P.rounds → Matrix (Fin (ancDim + 1) × P.M) (Fin (ancDim + 1) × P.M) ℂ
  unitaryA_mem : ∀ r, unitaryA r ∈ unitaryGroup (Fin (ancDim + 1) × P.M) ℂ
  /-- Dishonest Alice's final POVM on her ancilla register. -/
  measA : POVM OutA' (Fin (ancDim + 1))

/-- A cheating strategy for dishonest Bob against honest Alice in `P`, outputting in `OutB'`,
using finite-dimensional ancilla space `Fin (ancDim + 1)`. -/
structure CheatingBob (P : TwoPartyProtocol OutA OutB) (OutB' : Type) [Fintype OutB'] where
  /-- Dimension parameter `d` giving ancilla register `Fin (d + 1)`. -/
  ancDim : ℕ
  /-- Dishonest Bob's initial pure unit state. -/
  initB : EuclideanSpace ℂ (Fin (ancDim + 1))
  initB_norm : ‖initB‖ = 1
  /-- Dishonest Bob's round-`r` unitary on `P.M × Fin (ancDim + 1)`. -/
  unitaryB : Fin P.rounds → Matrix (P.M × Fin (ancDim + 1)) (P.M × Fin (ancDim + 1)) ℂ
  unitaryB_mem : ∀ r, unitaryB r ∈ unitaryGroup (P.M × Fin (ancDim + 1)) ℂ
  /-- Dishonest Bob's final POVM on his ancilla register. -/
  measB : POVM OutB' (Fin (ancDim + 1))

/-- Final global state when dishonest Alice executes `S` against honest Bob in `P`. -/
noncomputable def TwoPartyProtocol.aliceCheatState (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') :
    EuclideanSpace ℂ (Fin (S.ancDim + 1) × (P.M × P.B)) :=
  runRounds P.rounds S.unitaryA P.unitaryB (prodState S.initA (prodState P.initM P.initB))

theorem TwoPartyProtocol.aliceCheatState_eq (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') :
    P.aliceCheatState S =
      runRounds P.rounds S.unitaryA P.unitaryB
        (prodState S.initA (prodState P.initM P.initB)) := by rfl

theorem TwoPartyProtocol.norm_aliceCheatState (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') :
    ‖P.aliceCheatState S‖ = 1 := by
  rw [aliceCheatState, norm_runRounds P.rounds _ _ S.unitaryA_mem P.unitaryB_mem,
    norm_prodState, norm_prodState, S.initA_norm, P.initM_norm, P.initB_norm]
  ring

/-- Joint outcome probability `(a', b)` when dishonest Alice runs `S` against honest Bob. -/
noncomputable def TwoPartyProtocol.aliceCheatProb (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (a' : OutA') (b : OutB) : ℝ :=
  jointProb (M := P.M) S.measA P.measB (P.aliceCheatState S) a' b

theorem TwoPartyProtocol.aliceCheatProb_eq (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (a' : OutA') (b : OutB) :
    P.aliceCheatProb S a' b = jointProb (M := P.M) S.measA P.measB (P.aliceCheatState S) a' b := by
  rfl

theorem TwoPartyProtocol.aliceCheatProb_nonneg (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (a' : OutA') (b : OutB) :
    0 ≤ P.aliceCheatProb S a' b :=
  jointProb_nonneg (M := P.M) S.measA P.measB (P.aliceCheatState S) a' b

theorem TwoPartyProtocol.sum_aliceCheatProb (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') :
    ∑ a' : OutA', ∑ b : OutB, P.aliceCheatProb S a' b = 1 := by
  simp_rw [aliceCheatProb]
  rw [sum_jointProb, P.norm_aliceCheatState S, one_pow]

/-- Honest Bob's marginal output probability `b` under Alice's cheating strategy `S`. -/
noncomputable def TwoPartyProtocol.aliceCheatBobMarg (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (b : OutB) : ℝ :=
  ∑ a' : OutA', P.aliceCheatProb S a' b

theorem TwoPartyProtocol.aliceCheatBobMarg_eq (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (b : OutB) :
    P.aliceCheatBobMarg S b = ∑ a' : OutA', P.aliceCheatProb S a' b := by rfl

theorem TwoPartyProtocol.aliceCheatBobMarg_nonneg (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (b : OutB) :
    0 ≤ P.aliceCheatBobMarg S b :=
  Finset.sum_nonneg fun a' _ => P.aliceCheatProb_nonneg S a' b

theorem TwoPartyProtocol.aliceCheatBobMarg_le_one (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (S : CheatingAlice P OutA') (b : OutB) :
    P.aliceCheatBobMarg S b ≤ 1 := by
  calc P.aliceCheatBobMarg S b
      ≤ ∑ b' : OutB, P.aliceCheatBobMarg S b' :=
        Finset.single_le_sum (fun b' _ => P.aliceCheatBobMarg_nonneg S b') (Finset.mem_univ b)
    _ = ∑ a' : OutA', ∑ b' : OutB, P.aliceCheatProb S a' b' := by
        unfold aliceCheatBobMarg
        rw [Finset.sum_comm]
    _ = 1 := P.sum_aliceCheatProb S

/-- Final global state when dishonest Bob executes `S` against honest Alice in `P`. -/
noncomputable def TwoPartyProtocol.bobCheatState (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') :
    EuclideanSpace ℂ (P.A × (P.M × Fin (S.ancDim + 1))) :=
  runRounds P.rounds P.unitaryA S.unitaryB (prodState P.initA (prodState P.initM S.initB))

theorem TwoPartyProtocol.bobCheatState_eq (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') :
    P.bobCheatState S =
      runRounds P.rounds P.unitaryA S.unitaryB
        (prodState P.initA (prodState P.initM S.initB)) := by rfl

theorem TwoPartyProtocol.norm_bobCheatState (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') :
    ‖P.bobCheatState S‖ = 1 := by
  rw [bobCheatState, norm_runRounds P.rounds _ _ P.unitaryA_mem S.unitaryB_mem,
    norm_prodState, norm_prodState, P.initA_norm, P.initM_norm, S.initB_norm]
  ring

/-- Joint outcome probability `(a, b')` when dishonest Bob runs `S` against honest Alice. -/
noncomputable def TwoPartyProtocol.bobCheatProb (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) (b' : OutB') : ℝ :=
  jointProb (M := P.M) P.measA S.measB (P.bobCheatState S) a b'

theorem TwoPartyProtocol.bobCheatProb_eq (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) (b' : OutB') :
    P.bobCheatProb S a b' = jointProb (M := P.M) P.measA S.measB (P.bobCheatState S) a b' := by
  rfl

theorem TwoPartyProtocol.bobCheatProb_nonneg (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) (b' : OutB') :
    0 ≤ P.bobCheatProb S a b' :=
  jointProb_nonneg (M := P.M) P.measA S.measB (P.bobCheatState S) a b'

theorem TwoPartyProtocol.sum_bobCheatProb (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') :
    ∑ a : OutA, ∑ b' : OutB', P.bobCheatProb S a b' = 1 := by
  simp_rw [bobCheatProb]
  rw [sum_jointProb, P.norm_bobCheatState S, one_pow]

/-- Honest Alice's marginal output probability `a` under Bob's cheating strategy `S`. -/
noncomputable def TwoPartyProtocol.bobCheatAliceMarg (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) : ℝ :=
  ∑ b' : OutB', P.bobCheatProb S a b'

theorem TwoPartyProtocol.bobCheatAliceMarg_eq (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) :
    P.bobCheatAliceMarg S a = ∑ b' : OutB', P.bobCheatProb S a b' := by rfl

theorem TwoPartyProtocol.bobCheatAliceMarg_nonneg (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) :
    0 ≤ P.bobCheatAliceMarg S a :=
  Finset.sum_nonneg fun b' _ => P.bobCheatProb_nonneg S a b'

theorem TwoPartyProtocol.bobCheatAliceMarg_le_one (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (S : CheatingBob P OutB') (a : OutA) :
    P.bobCheatAliceMarg S a ≤ 1 := by
  calc P.bobCheatAliceMarg S a
      ≤ ∑ a' : OutA, P.bobCheatAliceMarg S a' :=
        Finset.single_le_sum (fun a' _ => P.bobCheatAliceMarg_nonneg S a') (Finset.mem_univ a)
    _ = 1 := P.sum_bobCheatProb S

end TwoPartyProtocolDefs

section HonestEmbedding

variable {OutA OutB : Type} [Fintype OutA] [Fintype OutB]

private lemma card_pos_of_norm_eq_one {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : 0 < Fintype.card ι := by
  by_contra h
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
  have hv0 : v = 0 := Subsingleton.elim v 0
  rw [hv0, norm_zero] at hv
  norm_num at hv

private lemma reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    U.reindex e e ∈ unitaryGroup κ ℂ := by
  have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_reindex, ← reindex_mul_eq,
    hUU, reindex_one_eq]

private lemma runRounds_reindex_left {A₁ A₂ M B : Type} [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype M] [Fintype B] [DecidableEq B]
    (e : A₁ ≃ A₂) :
    ∀ (r : ℕ) (uA : Fin r → Matrix (A₁ × M) (A₁ × M) ℂ)
      (uB : Fin r → Matrix (M × B) (M × B) ℂ) (ψ : EuclideanSpace ℂ (A₁ × (M × B))),
      runRounds r (fun i => (uA i).reindex (e.prodCongr (Equiv.refl M))
          (e.prodCongr (Equiv.refl M))) uB
        (WithLp.toLp 2 (fun p : A₂ × (M × B) => ψ.ofLp (e.symm p.1, p.2))) =
      WithLp.toLp 2 (fun p : A₂ × (M × B) => (runRounds r uA uB ψ).ofLp (e.symm p.1, p.2))
  | 0, _, _, _ => rfl
  | r + 1, uA, uB, ψ => by
    rw [runRounds_succ, runRounds_succ,
      runRounds_reindex_left e r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ]
    have hA : applyMat (liftA ((uA (Fin.last r)).reindex (e.prodCongr (Equiv.refl M))
          (e.prodCongr (Equiv.refl M))))
        (WithLp.toLp 2 (fun p : A₂ × (M × B) =>
          (runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ).ofLp
            (e.symm p.1, p.2))) =
      WithLp.toLp 2 (fun p : A₂ × (M × B) =>
        (applyMat (liftA (uA (Fin.last r)))
          (runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ)).ofLp
          (e.symm p.1, p.2)) := by
      ext ⟨a₂, m, b⟩
      simp only [applyMat, mulVec, dotProduct, liftA_apply, reindex_apply, submatrix_apply,
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
        Prod.map_apply]
      refine Fintype.sum_equiv (e.prodCongr (Equiv.refl (M × B))).symm _ _ ?_
      intro ⟨a₂', m', b'⟩
      simp
    rw [hA]
    ext ⟨a₂, m, b⟩
    simp only [applyMat, mulVec, dotProduct, liftB_apply]
    refine Fintype.sum_equiv (e.prodCongr (Equiv.refl (M × B))).symm _ _ ?_
    intro ⟨a₂', m', b'⟩
    simp

private lemma runRounds_reindex_right {A M B₁ B₂ : Type} [Fintype A] [DecidableEq A]
    [Fintype M] [Fintype B₁] [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]
    (e : B₁ ≃ B₂) :
    ∀ (r : ℕ) (uA : Fin r → Matrix (A × M) (A × M) ℂ)
      (uB : Fin r → Matrix (M × B₁) (M × B₁) ℂ) (ψ : EuclideanSpace ℂ (A × (M × B₁))),
      runRounds r uA (fun i => (uB i).reindex ((Equiv.refl M).prodCongr e)
          ((Equiv.refl M).prodCongr e))
        (WithLp.toLp 2 (fun p : A × (M × B₂) => ψ.ofLp (p.1, (p.2.1, e.symm p.2.2)))) =
      WithLp.toLp 2 (fun p : A × (M × B₂) =>
        (runRounds r uA uB ψ).ofLp (p.1, (p.2.1, e.symm p.2.2)))
  | 0, _, _, _ => rfl
  | r + 1, uA, uB, ψ => by
    rw [runRounds_succ, runRounds_succ,
      runRounds_reindex_right e r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ]
    have hA : applyMat (liftA (uA (Fin.last r)))
        (WithLp.toLp 2 (fun p : A × (M × B₂) =>
          (runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ).ofLp
            (p.1, (p.2.1, e.symm p.2.2)))) =
      WithLp.toLp 2 (fun p : A × (M × B₂) =>
        (applyMat (liftA (uA (Fin.last r)))
          (runRounds r (fun i => uA i.castSucc) (fun i => uB i.castSucc) ψ)).ofLp
          (p.1, (p.2.1, e.symm p.2.2))) := by
      ext ⟨a, m, b₂⟩
      simp only [applyMat, mulVec, dotProduct, liftA_apply]
      refine Fintype.sum_equiv ((Equiv.refl A).prodCongr ((Equiv.refl M).prodCongr e)).symm _ _ ?_
      intro ⟨a', m', b₂'⟩
      simp
    rw [hA]
    ext ⟨a, m, b₂⟩
    simp only [applyMat, mulVec, dotProduct, liftB_apply, reindex_apply, submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
      Prod.map_apply]
    refine Fintype.sum_equiv ((Equiv.refl A).prodCongr ((Equiv.refl M).prodCongr e)).symm _ _ ?_
    intro ⟨a', m', b₂'⟩
    simp

/-- Transfer a cheating Alice strategy from any finite ancilla type `A'` to `CheatingAlice`. -/
noncomputable def CheatingAlice.ofFintype (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA']
    (A' : Type) [Fintype A'] [DecidableEq A']
    (initA' : EuclideanSpace ℂ A') (hinit : ‖initA'‖ = 1)
    (uA' : Fin P.rounds → Matrix (A' × P.M) (A' × P.M) ℂ)
    (huA' : ∀ r, uA' r ∈ unitaryGroup (A' × P.M) ℂ)
    (measA' : POVM OutA' A') :
    CheatingAlice P OutA' :=
  let d := Fintype.card A' - 1
  have hd : Fintype.card A' = d + 1 := (Nat.sub_add_cancel (card_pos_of_norm_eq_one hinit)).symm
  let e : A' ≃ Fin (d + 1) := (Fintype.equivFin A').trans (finCongr hd)
  { ancDim := d
    initA := WithLp.toLp 2 (fun i => initA'.ofLp (e.symm i))
    initA_norm := by
      have hsq : ‖(WithLp.toLp 2 (fun i => initA'.ofLp (e.symm i)) :
          EuclideanSpace ℂ (Fin (d + 1)))‖ ^ 2 = ‖initA'‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hinit, one_pow] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => initA'.ofLp (e.symm i)) :
        EuclideanSpace ℂ (Fin (d + 1)))]
    unitaryA := fun r =>
      (uA' r).reindex (e.prodCongr (Equiv.refl P.M)) (e.prodCongr (Equiv.refl P.M))
    unitaryA_mem := fun r => reindex_mem_unitaryGroup _ (huA' r)
    measA := measA'.reindex e }

theorem TwoPartyProtocol.aliceCheatProb_ofFintype (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA']
    (A' : Type) [Fintype A'] [DecidableEq A']
    (initA' : EuclideanSpace ℂ A') (hinit : ‖initA'‖ = 1)
    (uA' : Fin P.rounds → Matrix (A' × P.M) (A' × P.M) ℂ)
    (huA' : ∀ r, uA' r ∈ unitaryGroup (A' × P.M) ℂ)
    (measA' : POVM OutA' A') (a' : OutA') (b : OutB) :
    P.aliceCheatProb (CheatingAlice.ofFintype P A' initA' hinit uA' huA' measA') a' b =
      jointProb (M := P.M) measA' P.measB
        (runRounds P.rounds uA' P.unitaryB (prodState initA' (prodState P.initM P.initB)))
        a' b := by
  unfold aliceCheatProb aliceCheatState jointProb CheatingAlice.ofFintype
  dsimp only
  set d := Fintype.card A' - 1
  have hd : Fintype.card A' = d + 1 := (Nat.sub_add_cancel (card_pos_of_norm_eq_one hinit)).symm
  set e : A' ≃ Fin (d + 1) := (Fintype.equivFin A').trans (finCongr hd)
  have hinit' : prodState (WithLp.toLp 2 (fun i => initA'.ofLp (e.symm i)))
        (prodState P.initM P.initB) =
      WithLp.toLp 2 (fun p : Fin (d + 1) × (P.M × P.B) =>
        (prodState initA' (prodState P.initM P.initB)).ofLp (e.symm p.1, p.2)) := by
    ext ⟨i, m, b'⟩
    simp [prodState_apply]
  have hst := runRounds_reindex_left e P.rounds uA' P.unitaryB
    (prodState initA' (prodState P.initM P.initB))
  rw [hinit', hst]
  have hjoint : jointPOVM (M := P.M) (measA'.reindex e) P.measB =
      (jointPOVM (M := P.M) measA' P.measB).reindex
        (e.prodCongr (Equiv.refl (P.M × P.B))) := by
    ext ⟨a₀, b₀⟩ ⟨i₁, m₁, b₁⟩ ⟨i₂, m₂, b₂⟩
    simp [jointPOVM, POVM.reindex]
  rw [hjoint]
  have hRe := congrArg Complex.re (POVM.ofReal_prob
    ((jointPOVM (M := P.M) measA' P.measB).reindex (e.prodCongr (Equiv.refl (P.M × P.B))))
    (WithLp.toLp 2 (fun p : Fin (d + 1) × (P.M × P.B) =>
      (runRounds P.rounds uA' P.unitaryB
        (prodState initA' (prodState P.initM P.initB))).ofLp (e.symm p.1, p.2))) (a', b))
  have hRe' := congrArg Complex.re (POVM.ofReal_prob
    (jointPOVM (M := P.M) measA' P.measB)
    (runRounds P.rounds uA' P.unitaryB (prodState initA' (prodState P.initM P.initB))) (a', b))
  simp only [Complex.ofReal_re] at hRe hRe'
  rw [hRe, hRe']
  exact congrArg Complex.re (star_dotProduct_submatrix_mulVec
    (e.prodCongr (Equiv.refl (P.M × P.B)))
    ((jointPOVM (M := P.M) measA' P.measB).effect (a', b))
    (runRounds P.rounds uA' P.unitaryB (prodState initA' (prodState P.initM P.initB))).ofLp)

/-- Transfer a cheating Bob strategy from any finite ancilla type `B'` to `CheatingBob`. -/
noncomputable def CheatingBob.ofFintype (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB']
    (B' : Type) [Fintype B'] [DecidableEq B']
    (initB' : EuclideanSpace ℂ B') (hinit : ‖initB'‖ = 1)
    (uB' : Fin P.rounds → Matrix (P.M × B') (P.M × B') ℂ)
    (huB' : ∀ r, uB' r ∈ unitaryGroup (P.M × B') ℂ)
    (measB' : POVM OutB' B') :
    CheatingBob P OutB' :=
  let d := Fintype.card B' - 1
  have hd : Fintype.card B' = d + 1 := (Nat.sub_add_cancel (card_pos_of_norm_eq_one hinit)).symm
  let e : B' ≃ Fin (d + 1) := (Fintype.equivFin B').trans (finCongr hd)
  { ancDim := d
    initB := WithLp.toLp 2 (fun i => initB'.ofLp (e.symm i))
    initB_norm := by
      have hsq : ‖(WithLp.toLp 2 (fun i => initB'.ofLp (e.symm i)) :
          EuclideanSpace ℂ (Fin (d + 1)))‖ ^ 2 = ‖initB'‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
      rw [hinit, one_pow] at hsq
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => initB'.ofLp (e.symm i)) :
        EuclideanSpace ℂ (Fin (d + 1)))]
    unitaryB := fun r =>
      (uB' r).reindex ((Equiv.refl P.M).prodCongr e) ((Equiv.refl P.M).prodCongr e)
    unitaryB_mem := fun r => reindex_mem_unitaryGroup _ (huB' r)
    measB := measB'.reindex e }

theorem TwoPartyProtocol.bobCheatProb_ofFintype (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB']
    (B' : Type) [Fintype B'] [DecidableEq B']
    (initB' : EuclideanSpace ℂ B') (hinit : ‖initB'‖ = 1)
    (uB' : Fin P.rounds → Matrix (P.M × B') (P.M × B') ℂ)
    (huB' : ∀ r, uB' r ∈ unitaryGroup (P.M × B') ℂ)
    (measB' : POVM OutB' B') (a : OutA) (b' : OutB') :
    P.bobCheatProb (CheatingBob.ofFintype P B' initB' hinit uB' huB' measB') a b' =
      jointProb (M := P.M) P.measA measB'
        (runRounds P.rounds P.unitaryA uB' (prodState P.initA (prodState P.initM initB')))
        a b' := by
  unfold bobCheatProb bobCheatState jointProb CheatingBob.ofFintype
  dsimp only
  set d := Fintype.card B' - 1
  have hd : Fintype.card B' = d + 1 := (Nat.sub_add_cancel (card_pos_of_norm_eq_one hinit)).symm
  set e : B' ≃ Fin (d + 1) := (Fintype.equivFin B').trans (finCongr hd)
  have hinit' : prodState P.initA (prodState P.initM
        (WithLp.toLp 2 (fun i => initB'.ofLp (e.symm i)))) =
      WithLp.toLp 2 (fun p : P.A × (P.M × Fin (d + 1)) =>
        (prodState P.initA (prodState P.initM initB')).ofLp (p.1, (p.2.1, e.symm p.2.2))) := by
    ext ⟨a₀, m, i⟩
    simp [prodState_apply]
  have hst := runRounds_reindex_right e P.rounds P.unitaryA uB'
    (prodState P.initA (prodState P.initM initB'))
  rw [hinit', hst]
  have hjoint : jointPOVM (M := P.M) P.measA (measB'.reindex e) =
      (jointPOVM (M := P.M) P.measA measB').reindex
        ((Equiv.refl P.A).prodCongr ((Equiv.refl P.M).prodCongr e)) := by
    ext ⟨a₀, b₀⟩ ⟨a₁, m₁, i₁⟩ ⟨a₂, m₂, i₂⟩
    simp [jointPOVM, POVM.reindex]
  rw [hjoint]
  have hRe := congrArg Complex.re (POVM.ofReal_prob
    ((jointPOVM (M := P.M) P.measA measB').reindex
      ((Equiv.refl P.A).prodCongr ((Equiv.refl P.M).prodCongr e)))
    (WithLp.toLp 2 (fun p : P.A × (P.M × Fin (d + 1)) =>
      (runRounds P.rounds P.unitaryA uB'
        (prodState P.initA (prodState P.initM initB'))).ofLp (p.1, (p.2.1, e.symm p.2.2))))
    (a, b'))
  have hRe' := congrArg Complex.re (POVM.ofReal_prob
    (jointPOVM (M := P.M) P.measA measB')
    (runRounds P.rounds P.unitaryA uB' (prodState P.initA (prodState P.initM initB'))) (a, b'))
  simp only [Complex.ofReal_re] at hRe hRe'
  rw [hRe, hRe']
  exact congrArg Complex.re (star_dotProduct_submatrix_mulVec
    ((Equiv.refl P.A).prodCongr ((Equiv.refl P.M).prodCongr e))
    ((jointPOVM (M := P.M) P.measA measB').effect (a, b'))
    (runRounds P.rounds P.unitaryA uB' (prodState P.initA (prodState P.initM initB'))).ofLp)

/-- Honest Alice embedded as a `CheatingAlice` strategy (with arbitrary post-processing POVM on
`P.A`). -/
noncomputable def CheatingAlice.honestWithPOVM (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (measA' : POVM OutA' P.A) : CheatingAlice P OutA' :=
  CheatingAlice.ofFintype P P.A P.initA P.initA_norm P.unitaryA P.unitaryA_mem measA'

/-- Honest Bob embedded as a `CheatingBob` strategy (with arbitrary post-processing POVM on
`P.B`). -/
noncomputable def CheatingBob.honestWithPOVM (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (measB' : POVM OutB' P.B) : CheatingBob P OutB' :=
  CheatingBob.ofFintype P P.B P.initB P.initB_norm P.unitaryB P.unitaryB_mem measB'

theorem TwoPartyProtocol.aliceCheatProb_honestWithPOVM (P : TwoPartyProtocol OutA OutB)
    {OutA' : Type} [Fintype OutA'] (measA' : POVM OutA' P.A) (a' : OutA') (b : OutB) :
    P.aliceCheatProb (CheatingAlice.honestWithPOVM P measA') a' b =
      jointProb (M := P.M) measA' P.measB P.finalState a' b :=
  P.aliceCheatProb_ofFintype P.A P.initA P.initA_norm P.unitaryA P.unitaryA_mem measA' a' b

theorem TwoPartyProtocol.bobCheatProb_honestWithPOVM (P : TwoPartyProtocol OutA OutB)
    {OutB' : Type} [Fintype OutB'] (measB' : POVM OutB' P.B) (a : OutA) (b' : OutB') :
    P.bobCheatProb (CheatingBob.honestWithPOVM P measB') a b' =
      jointProb (M := P.M) P.measA measB' P.finalState a b' :=
  P.bobCheatProb_ofFintype P.B P.initB P.initB_norm P.unitaryB P.unitaryB_mem measB' a b'

theorem TwoPartyProtocol.aliceCheatProb_honest (P : TwoPartyProtocol OutA OutB)
    (a : OutA) (b : OutB) :
    P.aliceCheatProb (CheatingAlice.honestWithPOVM P P.measA) a b = P.honestProb a b :=
  P.aliceCheatProb_honestWithPOVM P.measA a b

theorem TwoPartyProtocol.bobCheatProb_honest (P : TwoPartyProtocol OutA OutB)
    (a : OutA) (b : OutB) :
    P.bobCheatProb (CheatingBob.honestWithPOVM P P.measB) a b = P.honestProb a b :=
  P.bobCheatProb_honestWithPOVM P.measB a b

end HonestEmbedding

section RabinOTDefs

/-- A two-party quantum protocol for Rabin oblivious transfer (Definition 1.1, `main.tex:141-146`):
Alice outputs `Option Bool` (`some g` asserts receipt of bit `g`; `none` is `NULL`), and Bob
outputs `Bool` (his data bit `y`). -/
abbrev ROTProtocol := TwoPartyProtocol (Option Bool) Bool

/-- Alice's assertion bit (`main.tex:163`): `false` (`a = 0`) if Alice asserts receipt of `y`
(`some g`), and `true` (`a = 1`) if Alice asserts `NULL` (`none`). -/
@[expose] def assertBit : Option Bool → Bool
  | some _ => false
  | none => true

theorem assertBit_some (b : Bool) : assertBit (some b) = false := rfl

theorem assertBit_none : assertBit none = true := rfl

/-- Completeness for Rabin oblivious transfer (`main.tex:141-150`): when honest, Bob's bit `y` is
uniformly random, and Alice outputs `some y` with probability `1/2` (`1/4` per `y`) or `NULL`
(`none`) with probability `1/2` (`1/4` per `y`), never outputting `some (!y)`. -/
@[expose] def IsROTComplete (P : ROTProtocol) : Prop :=
  (∀ y : Bool, P.honestProb (some y) y = 1 / 4) ∧
  (∀ y : Bool, P.honestProb none y = 1 / 4)

theorem IsROTComplete.honestProb_wrong {P : ROTProtocol} (hP : IsROTComplete P) (y : Bool) :
    P.honestProb (some (!y)) y = 0 := by
  have hsum := P.sum_honestProb
  rw [Fintype.sum_option, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool] at hsum
  have h1 := hP.1 false
  have h2 := hP.1 true
  have h3 := hP.2 false
  have h4 := hP.2 true
  have hnn1 := P.honestProb_nonneg (some false) true
  have hnn2 := P.honestProb_nonneg (some true) false
  cases y <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- Dishonest Alice's probability of learning Bob's bit `y` under cheating strategy `S`. -/
noncomputable def rotAliceSuccessProb (P : ROTProtocol) (S : CheatingAlice P Bool) : ℝ :=
  ∑ y : Bool, P.aliceCheatProb S y y

theorem rotAliceSuccessProb_eq (P : ROTProtocol) (S : CheatingAlice P Bool) :
    rotAliceSuccessProb P S = ∑ y : Bool, P.aliceCheatProb S y y := by rfl

theorem rotAliceSuccessProb_nonneg (P : ROTProtocol) (S : CheatingAlice P Bool) :
    0 ≤ rotAliceSuccessProb P S :=
  Finset.sum_nonneg fun y _ => P.aliceCheatProb_nonneg S y y

theorem rotAliceSuccessProb_le_one (P : ROTProtocol) (S : CheatingAlice P Bool) :
    rotAliceSuccessProb P S ≤ 1 := by
  calc rotAliceSuccessProb P S
      = ∑ y : Bool, P.aliceCheatProb S y y := rfl
    _ ≤ ∑ y : Bool, ∑ b : Bool, P.aliceCheatProb S y b :=
        Finset.sum_le_sum fun y _ =>
          Finset.single_le_sum (fun b _ => P.aliceCheatProb_nonneg S y b) (Finset.mem_univ y)
    _ = 1 := P.sum_aliceCheatProb S

/-- Optimal cheating probability `P_A^*` of dishonest Alice in ROT protocol `P`
(`main.tex:152-157`). -/
noncomputable def rotAliceCheatingProb (P : ROTProtocol) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingAlice P Bool, p = rotAliceSuccessProb P S }

/-- Dishonest Bob's probability of guessing Alice's assertion bit `a` under strategy `S`. -/
noncomputable def rotBobSuccessProb (P : ROTProtocol) (S : CheatingBob P Bool) : ℝ :=
  ∑ a : Option Bool, P.bobCheatProb S a (assertBit a)

theorem rotBobSuccessProb_eq (P : ROTProtocol) (S : CheatingBob P Bool) :
    rotBobSuccessProb P S = ∑ a : Option Bool, P.bobCheatProb S a (assertBit a) := by rfl

theorem rotBobSuccessProb_nonneg (P : ROTProtocol) (S : CheatingBob P Bool) :
    0 ≤ rotBobSuccessProb P S :=
  Finset.sum_nonneg fun a _ => P.bobCheatProb_nonneg S a (assertBit a)

theorem rotBobSuccessProb_le_one (P : ROTProtocol) (S : CheatingBob P Bool) :
    rotBobSuccessProb P S ≤ 1 := by
  calc rotBobSuccessProb P S
      = ∑ a : Option Bool, P.bobCheatProb S a (assertBit a) := rfl
    _ ≤ ∑ a : Option Bool, ∑ b' : Bool, P.bobCheatProb S a b' :=
        Finset.sum_le_sum fun a _ =>
          Finset.single_le_sum (fun b' _ => P.bobCheatProb_nonneg S a b')
            (Finset.mem_univ (assertBit a))
    _ = 1 := P.sum_bobCheatProb S

/-- Optimal cheating probability `P_B^*` of dishonest Bob in ROT protocol `P`
(`main.tex:158-167`). -/
noncomputable def rotBobCheatingProb (P : ROTProtocol) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingBob P Bool, p = rotBobSuccessProb P S }

/-- Alice's cheating advantage `γ_A = P_A^* / (3/4)` (`main.tex:174`). -/
noncomputable def rotGammaA (P : ROTProtocol) : ℝ :=
  rotAliceCheatingProb P / (3 / 4)

/-- Bob's cheating advantage `γ_B = P_B^* / (1/2)` (`main.tex:175`). -/
noncomputable def rotGammaB (P : ROTProtocol) : ℝ :=
  rotBobCheatingProb P / (1 / 2)

/-- Overall cheating advantage `γ = max { γ_A, γ_B }` (`main.tex:173`). -/
noncomputable def rotGamma (P : ROTProtocol) : ℝ :=
  max (rotGammaA P) (rotGammaB P)

theorem rotGammaA_eq (P : ROTProtocol) : rotGammaA P = rotAliceCheatingProb P / (3 / 4) := by
  rfl

theorem rotGammaB_eq (P : ROTProtocol) : rotGammaB P = rotBobCheatingProb P / (1 / 2) := by
  rfl

theorem rotGamma_eq (P : ROTProtocol) : rotGamma P = max (rotGammaA P) (rotGammaB P) := by
  rfl

private noncomputable def guessOnNullPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM (Option Bool) ι) : POVM Bool ι where
  effect g := M.effect (some g) + (2⁻¹ : ℂ) • M.effect none
  posSemidef g :=
    (M.posSemidef (some g)).add
      ((M.posSemidef none).smul (show (0 : ℂ) ≤ 2⁻¹ by rw [Complex.nonneg_iff]; norm_num))
  sum_effect := by
    rw [Fintype.sum_bool]
    have hsum := M.sum_effect
    rw [Fintype.sum_option, Fintype.sum_bool] at hsum
    have hhalf : (2⁻¹ : ℂ) • M.effect none + (2⁻¹ : ℂ) • M.effect none = M.effect none := by
      rw [← add_smul]
      norm_num
    calc (M.effect (some true) + (2⁻¹ : ℂ) • M.effect none) +
          (M.effect (some false) + (2⁻¹ : ℂ) • M.effect none)
        = (M.effect (some true) + M.effect (some false)) +
          ((2⁻¹ : ℂ) • M.effect none + (2⁻¹ : ℂ) • M.effect none) := by abel
      _ = M.effect none + (M.effect (some true) + M.effect (some false)) := by rw [hhalf, add_comm]
      _ = 1 := hsum

private noncomputable def uniformBoolPOVM (ι : Type*) [Fintype ι] [DecidableEq ι] :
    POVM Bool ι where
  effect _ := (2⁻¹ : ℂ) • (1 : Matrix ι ι ℂ)
  posSemidef _ :=
    PosSemidef.one.smul (show (0 : ℂ) ≤ 2⁻¹ by rw [Complex.nonneg_iff]; norm_num)
  sum_effect := by
    rw [Fintype.sum_bool, ← add_smul]
    norm_num

theorem rotAliceCheatingProb_bddAbove (P : ROTProtocol) :
    BddAbove { p : ℝ | ∃ S : CheatingAlice P Bool, p = rotAliceSuccessProb P S } :=
  ⟨1, by rintro p ⟨S, rfl⟩; exact rotAliceSuccessProb_le_one P S⟩

theorem rotBobCheatingProb_bddAbove (P : ROTProtocol) :
    BddAbove { p : ℝ | ∃ S : CheatingBob P Bool, p = rotBobSuccessProb P S } :=
  ⟨1, by rintro p ⟨S, rfl⟩; exact rotBobSuccessProb_le_one P S⟩

theorem rotAliceSuccessProb_le_cheatingProb (P : ROTProtocol) (S : CheatingAlice P Bool) :
    rotAliceSuccessProb P S ≤ rotAliceCheatingProb P :=
  le_csSup (rotAliceCheatingProb_bddAbove P) ⟨S, rfl⟩

theorem rotBobSuccessProb_le_cheatingProb (P : ROTProtocol) (S : CheatingBob P Bool) :
    rotBobSuccessProb P S ≤ rotBobCheatingProb P :=
  le_csSup (rotBobCheatingProb_bddAbove P) ⟨S, rfl⟩

theorem rotAliceCheatingProb_le {P : ROTProtocol} {c : ℝ}
    (h : ∀ S : CheatingAlice P Bool, rotAliceSuccessProb P S ≤ c) :
    rotAliceCheatingProb P ≤ c := by
  have hne : { p : ℝ | ∃ S : CheatingAlice P Bool, p = rotAliceSuccessProb P S }.Nonempty :=
    ⟨_, CheatingAlice.honestWithPOVM P (uniformBoolPOVM P.A), rfl⟩
  exact csSup_le hne fun p ⟨S, hp⟩ => hp ▸ h S

theorem rotBobCheatingProb_le {P : ROTProtocol} {c : ℝ}
    (h : ∀ S : CheatingBob P Bool, rotBobSuccessProb P S ≤ c) :
    rotBobCheatingProb P ≤ c := by
  have hne : { p : ℝ | ∃ S : CheatingBob P Bool, p = rotBobSuccessProb P S }.Nonempty :=
    ⟨_, CheatingBob.honestWithPOVM P (uniformBoolPOVM P.B), rfl⟩
  exact csSup_le hne fun p ⟨S, hp⟩ => hp ▸ h S

theorem rotAliceCheatingProb_le_one (P : ROTProtocol) : rotAliceCheatingProb P ≤ 1 :=
  rotAliceCheatingProb_le (rotAliceSuccessProb_le_one P)

theorem rotBobCheatingProb_le_one (P : ROTProtocol) : rotBobCheatingProb P ≤ 1 :=
  rotBobCheatingProb_le (rotBobSuccessProb_le_one P)

/-- Baseline lower bound `P_A^* ≥ 3/4` for every complete ROT protocol (`main.tex:157`):
Alice follows the protocol honestly and guesses uniformly at random on `NULL`. -/
theorem rotAliceCheatingProb_ge_three_fourths {P : ROTProtocol} (hP : IsROTComplete P) :
    3 / 4 ≤ rotAliceCheatingProb P := by
  let S := CheatingAlice.honestWithPOVM P (guessOnNullPOVM P.measA)
  have hS : rotAliceSuccessProb P S = 3 / 4 := by
    unfold rotAliceSuccessProb
    have hterm : ∀ y : Bool,
        P.aliceCheatProb S y y = P.honestProb (some y) y + (1 / 2) * P.honestProb none y := by
      intro y
      rw [show S = CheatingAlice.ofFintype P P.A P.initA P.initA_norm P.unitaryA P.unitaryA_mem
          (guessOnNullPOVM P.measA) from rfl, P.aliceCheatProb_ofFintype]
      change jointProb (M := P.M) (guessOnNullPOVM P.measA) P.measB P.finalState y y =
        jointProb (M := P.M) P.measA P.measB P.finalState (some y) y +
          (1 / 2) * jointProb (M := P.M) P.measA P.measB P.finalState none y
      simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect,
        guessOnNullPOVM]
      rw [Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.add_mul, Matrix.smul_mul,
        trace_add, trace_smul, Complex.add_re]
      simp only [smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.inv_im]
      ring
    rw [Fintype.sum_bool, hterm false, hterm true, hP.1 false, hP.1 true, hP.2 false, hP.2 true]
    norm_num
  exact hS ▸ rotAliceSuccessProb_le_cheatingProb P S

/-- Baseline lower bound `P_B^* ≥ 1/2` for every ROT protocol (`main.tex:166`):
Bob follows the protocol honestly and guesses Alice's assertion bit uniformly at random. -/
theorem rotBobCheatingProb_ge_half (P : ROTProtocol) :
    1 / 2 ≤ rotBobCheatingProb P := by
  let S := CheatingBob.honestWithPOVM P (uniformBoolPOVM P.B)
  have hS : rotBobSuccessProb P S = 1 / 2 := by
    unfold rotBobSuccessProb
    have hterm : ∀ a : Option Bool,
        P.bobCheatProb S a (assertBit a) =
          (1 / 2) * ∑ y : Bool, P.honestProb a y := by
      intro a
      rw [show S = CheatingBob.ofFintype P P.B P.initB P.initB_norm P.unitaryB P.unitaryB_mem
          (uniformBoolPOVM P.B) from rfl, P.bobCheatProb_ofFintype]
      change jointProb (M := P.M) P.measA (uniformBoolPOVM P.B) P.finalState a (assertBit a) =
        (1 / 2) * ∑ y : Bool, jointProb (M := P.M) P.measA P.measB P.finalState a y
      rw [sum_jointProb_right]
      simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect,
        uniformBoolPOVM]
      rw [Matrix.kronecker_smul, Matrix.kronecker_smul, one_kronecker_one, Matrix.smul_mul,
        trace_smul, trace_kronecker_one_mul]
      simp only [smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.inv_im]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, P.sum_honestProb]
    norm_num
  exact hS ▸ rotBobSuccessProb_le_cheatingProb P S

theorem rotGammaA_ge_one {P : ROTProtocol} (hP : IsROTComplete P) : 1 ≤ rotGammaA P := by
  unfold rotGammaA
  have h := rotAliceCheatingProb_ge_three_fourths hP
  linarith

theorem rotGammaB_ge_one (P : ROTProtocol) : 1 ≤ rotGammaB P := by
  unfold rotGammaB
  have h := rotBobCheatingProb_ge_half P
  linarith

theorem rotGamma_ge_one (P : ROTProtocol) : 1 ≤ rotGamma P :=
  le_trans (rotGammaB_ge_one P) (le_max_right _ _)

/-- Upper bound `γ ≤ 2` (`main.tex:180`), since `P_A^* ≤ 1` and `P_B^* ≤ 1`. -/
theorem rotGamma_le_two (P : ROTProtocol) : rotGamma P ≤ 2 := by
  unfold rotGamma rotGammaA rotGammaB
  have hA := rotAliceCheatingProb_le_one P
  have hB := rotBobCheatingProb_le_one P
  exact max_le (by linarith) (by linarith)

end RabinOTDefs

section OT12Defs

/-- A two-party quantum protocol for 1-out-of-2 oblivious transfer (Definition A.1,
`main.tex:623-629`): Alice outputs `(a, z) : Bool × Bool` (choice bit `a` and learned bit `z`)
and Bob outputs `(x₀, x₁) : Bool × Bool`. -/
abbrev OT12Protocol := TwoPartyProtocol (Bool × Bool) (Bool × Bool)

/-- Completeness for 1-out-of-2 OT (`main.tex:623-633`): `a, x₀, x₁` are independent uniform bits
and honest Alice always outputs `z = x_a`. -/
@[expose] def IsOT12Complete (P : OT12Protocol) : Prop :=
  ∀ a x₀ x₁ : Bool, P.honestProb (a, if a then x₁ else x₀) (x₀, x₁) = 1 / 8

/-- Optimal cheating probability `P_A^{OT}` of dishonest Alice learning both `(x₀, x₁)`
(`main.tex:635-639`). -/
noncomputable def ot12AliceCheatingProb (P : OT12Protocol) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingAlice P (Bool × Bool),
    p = ∑ x : Bool × Bool, P.aliceCheatProb S x x }

/-- Optimal cheating probability `P_B^{OT}` of dishonest Bob learning Alice's choice bit `a`
(`main.tex:641-645`). -/
noncomputable def ot12BobCheatingProb (P : OT12Protocol) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingBob P Bool,
    p = ∑ az : Bool × Bool, P.bobCheatProb S az az.1 }

theorem ot12AliceCheatingProb_bddAbove (P : OT12Protocol) :
    BddAbove { p : ℝ | ∃ S : CheatingAlice P (Bool × Bool),
      p = ∑ x : Bool × Bool, P.aliceCheatProb S x x } := by
  refine ⟨1, ?_⟩
  rintro p ⟨S, rfl⟩
  calc ∑ x : Bool × Bool, P.aliceCheatProb S x x
      ≤ ∑ x : Bool × Bool, ∑ y : Bool × Bool, P.aliceCheatProb S x y :=
        Finset.sum_le_sum fun x _ =>
          Finset.single_le_sum (fun y _ => P.aliceCheatProb_nonneg S x y) (Finset.mem_univ x)
    _ = 1 := P.sum_aliceCheatProb S

theorem ot12BobCheatingProb_bddAbove (P : OT12Protocol) :
    BddAbove { p : ℝ | ∃ S : CheatingBob P Bool,
      p = ∑ az : Bool × Bool, P.bobCheatProb S az az.1 } := by
  refine ⟨1, ?_⟩
  rintro p ⟨S, rfl⟩
  calc ∑ az : Bool × Bool, P.bobCheatProb S az az.1
      ≤ ∑ az : Bool × Bool, ∑ b' : Bool, P.bobCheatProb S az b' :=
        Finset.sum_le_sum fun az _ =>
          Finset.single_le_sum (fun b' _ => P.bobCheatProb_nonneg S az b') (Finset.mem_univ az.1)
    _ = 1 := P.sum_bobCheatProb S

private noncomputable def guessOtherBitPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : POVM (Bool × Bool) ι) : POVM (Bool × Bool) ι where
  effect x := (2⁻¹ : ℂ) • (M.effect (false, x.1) + M.effect (true, x.2))
  posSemidef x :=
    ((M.posSemidef (false, x.1)).add (M.posSemidef (true, x.2))).smul
      (show (0 : ℂ) ≤ 2⁻¹ by rw [Complex.nonneg_iff]; norm_num)
  sum_effect := by
    have hsum := M.sum_effect
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hsum
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hhalf : ∀ A : Matrix ι ι ℂ, (2⁻¹ : ℂ) • A + (2⁻¹ : ℂ) • A = A := fun A => by
      rw [← add_smul]; norm_num
    simp only [smul_add]
    calc ((2⁻¹ : ℂ) • M.effect (false, true) + (2⁻¹ : ℂ) • M.effect (true, true)) +
          ((2⁻¹ : ℂ) • M.effect (false, true) + (2⁻¹ : ℂ) • M.effect (true, false)) +
          (((2⁻¹ : ℂ) • M.effect (false, false) + (2⁻¹ : ℂ) • M.effect (true, true)) +
          ((2⁻¹ : ℂ) • M.effect (false, false) + (2⁻¹ : ℂ) • M.effect (true, false)))
        = ((2⁻¹ : ℂ) • M.effect (true, true) + (2⁻¹ : ℂ) • M.effect (true, true)) +
          ((2⁻¹ : ℂ) • M.effect (true, false) + (2⁻¹ : ℂ) • M.effect (true, false)) +
          (((2⁻¹ : ℂ) • M.effect (false, true) + (2⁻¹ : ℂ) • M.effect (false, true)) +
          ((2⁻¹ : ℂ) • M.effect (false, false) + (2⁻¹ : ℂ) • M.effect (false, false))) := by abel
      _ = M.effect (true, true) + M.effect (true, false) +
          (M.effect (false, true) + M.effect (false, false)) := by simp only [hhalf]
      _ = 1 := hsum

/-- Baseline lower bound `P_A^{OT} ≥ 1/2` (`main.tex:639`): Alice executes honestly and guesses the
unknown bit uniformly at random. -/
theorem ot12AliceCheatingProb_ge_half {P : OT12Protocol} (hP : IsOT12Complete P) :
    1 / 2 ≤ ot12AliceCheatingProb P := by
  let S := CheatingAlice.honestWithPOVM P (guessOtherBitPOVM P.measA)
  have hS : ∑ x : Bool × Bool, P.aliceCheatProb S x x = 1 / 2 := by
    have hterm : ∀ x : Bool × Bool,
        P.aliceCheatProb S x x =
          (1 / 2) * (P.honestProb (false, x.1) x + P.honestProb (true, x.2) x) := by
      intro x
      rw [show S = CheatingAlice.ofFintype P P.A P.initA P.initA_norm P.unitaryA P.unitaryA_mem
          (guessOtherBitPOVM P.measA) from rfl, P.aliceCheatProb_ofFintype]
      change jointProb (M := P.M) (guessOtherBitPOVM P.measA) P.measB P.finalState x x =
        (1 / 2) * (jointProb (M := P.M) P.measA P.measB P.finalState (false, x.1) x +
          jointProb (M := P.M) P.measA P.measB P.finalState (true, x.2) x)
      simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect,
        guessOtherBitPOVM]
      rw [Matrix.smul_kronecker, Matrix.add_kronecker, Matrix.smul_mul, Matrix.add_mul,
        trace_smul, trace_add]
      simp only [smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.inv_re,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, Complex.inv_im]
      ring
    simp_rw [hterm]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h00 := hP false false false
    have h01 := hP false false true
    have h10 := hP false true false
    have h11 := hP false true true
    have t00 := hP true false false
    have t01 := hP true false true
    have t10 := hP true true false
    have t11 := hP true true true
    simp only [Bool.false_eq_true, ↓reduceIte] at h00 h01 h10 h11 t00 t01 t10 t11
    linarith
  exact hS ▸ le_csSup (ot12AliceCheatingProb_bddAbove P) ⟨S, rfl⟩

/-- Baseline lower bound `P_B^{OT} ≥ 1/2` (`main.tex:645`): Bob executes honestly and guesses
Alice's choice bit uniformly at random. -/
theorem ot12BobCheatingProb_ge_half (P : OT12Protocol) :
    1 / 2 ≤ ot12BobCheatingProb P := by
  let S := CheatingBob.honestWithPOVM P (uniformBoolPOVM P.B)
  have hS : ∑ az : Bool × Bool, P.bobCheatProb S az az.1 = 1 / 2 := by
    have hterm : ∀ az : Bool × Bool,
        P.bobCheatProb S az az.1 = (1 / 2) * ∑ x : Bool × Bool, P.honestProb az x := by
      intro az
      rw [show S = CheatingBob.ofFintype P P.B P.initB P.initB_norm P.unitaryB P.unitaryB_mem
          (uniformBoolPOVM P.B) from rfl, P.bobCheatProb_ofFintype]
      change jointProb (M := P.M) P.measA (uniformBoolPOVM P.B) P.finalState az az.1 =
        (1 / 2) * ∑ x : Bool × Bool, jointProb (M := P.M) P.measA P.measB P.finalState az x
      rw [sum_jointProb_right]
      simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect,
        uniformBoolPOVM]
      rw [Matrix.kronecker_smul, Matrix.kronecker_smul, one_kronecker_one, Matrix.smul_mul,
        trace_smul, trace_kronecker_one_mul]
      simp only [smul_eq_mul, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.inv_im]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, P.sum_honestProb]
    norm_num
  exact hS ▸ le_csSup (ot12BobCheatingProb_bddAbove P) ⟨S, rfl⟩

end OT12Defs

section CoinFlippingDefs

/-- A two-party quantum protocol for coin flipping (Definition A.2, `main.tex:652-654`):
each party outputs `Option Bool`, where `some false` = `HEADS`/`0`, `some true` = `TAILS`/`1`,
and `none` = `ABORT`. -/
abbrev CFProtocol := TwoPartyProtocol (Option Bool) (Option Bool)

/-- `z`-completeness for a (possibly unbalanced) coin flipping protocol: neither party aborts,
they always agree, and they output `HEADS` (`some false`) with probability `z` and `TAILS`
(`some true`) with probability `1 - z`. -/
@[expose] def IsCFComplete (z : ℝ) (P : CFProtocol) : Prop :=
  P.honestProb (some false) (some false) = z ∧
  P.honestProb (some true) (some true) = 1 - z

/-- Standard (balanced) completeness for strong or weak coin flipping (`z = 1/2`,
`main.tex:542, 658`). -/
abbrev IsBalancedCFComplete (P : CFProtocol) : Prop :=
  IsCFComplete (1 / 2) P

/-- Maximum probability `P_{A,d}` with which dishonest Alice forces honest Bob to accept outcome
`d : Bool` (`main.tex:659-663`). -/
noncomputable def cfAliceCheatingProb (P : CFProtocol) (d : Bool) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingAlice P Unit, p = P.aliceCheatBobMarg S (some d) }

/-- Maximum probability `P_{B,d}` with which dishonest Bob forces honest Alice to accept outcome
`d : Bool` (`main.tex:664-668`). -/
noncomputable def cfBobCheatingProb (P : CFProtocol) (d : Bool) : ℝ :=
  sSup { p : ℝ | ∃ S : CheatingBob P Unit, p = P.bobCheatAliceMarg S (some d) }

theorem cfAliceCheatingProb_bddAbove (P : CFProtocol) (d : Bool) :
    BddAbove { p : ℝ | ∃ S : CheatingAlice P Unit, p = P.aliceCheatBobMarg S (some d) } :=
  ⟨1, by rintro p ⟨S, rfl⟩; exact P.aliceCheatBobMarg_le_one S (some d)⟩

theorem cfBobCheatingProb_bddAbove (P : CFProtocol) (d : Bool) :
    BddAbove { p : ℝ | ∃ S : CheatingBob P Unit, p = P.bobCheatAliceMarg S (some d) } :=
  ⟨1, by rintro p ⟨S, rfl⟩; exact P.bobCheatAliceMarg_le_one S (some d)⟩

theorem aliceCheatBobMarg_le_cfAliceCheatingProb (P : CFProtocol)
    (S : CheatingAlice P Unit) (d : Bool) :
    P.aliceCheatBobMarg S (some d) ≤ cfAliceCheatingProb P d :=
  le_csSup (cfAliceCheatingProb_bddAbove P d) ⟨S, rfl⟩

theorem bobCheatAliceMarg_le_cfBobCheatingProb (P : CFProtocol)
    (S : CheatingBob P Unit) (d : Bool) :
    P.bobCheatAliceMarg S (some d) ≤ cfBobCheatingProb P d :=
  le_csSup (cfBobCheatingProb_bddAbove P d) ⟨S, rfl⟩

theorem cfAliceCheatingProb_le {P : CFProtocol} {d : Bool} {c : ℝ}
    (h : ∀ S : CheatingAlice P Unit, P.aliceCheatBobMarg S (some d) ≤ c) :
    cfAliceCheatingProb P d ≤ c := by
  have hne : { p : ℝ | ∃ S : CheatingAlice P Unit,
      p = P.aliceCheatBobMarg S (some d) }.Nonempty :=
    ⟨_, CheatingAlice.honestWithPOVM P (POVM.const ()), rfl⟩
  exact csSup_le hne fun p ⟨S, hp⟩ => hp ▸ h S

theorem cfBobCheatingProb_le {P : CFProtocol} {d : Bool} {c : ℝ}
    (h : ∀ S : CheatingBob P Unit, P.bobCheatAliceMarg S (some d) ≤ c) :
    cfBobCheatingProb P d ≤ c := by
  have hne : { p : ℝ | ∃ S : CheatingBob P Unit,
      p = P.bobCheatAliceMarg S (some d) }.Nonempty :=
    ⟨_, CheatingBob.honestWithPOVM P (POVM.const ()), rfl⟩
  exact csSup_le hne fun p ⟨S, hp⟩ => hp ▸ h S

theorem cfAliceCheatingProb_le_one (P : CFProtocol) (d : Bool) :
    cfAliceCheatingProb P d ≤ 1 :=
  cfAliceCheatingProb_le fun S => P.aliceCheatBobMarg_le_one S (some d)

theorem cfBobCheatingProb_le_one (P : CFProtocol) (d : Bool) :
    cfBobCheatingProb P d ≤ 1 :=
  cfBobCheatingProb_le fun S => P.bobCheatAliceMarg_le_one S (some d)

theorem cfAliceCheatingProb_ge_honest {z : ℝ} {P : CFProtocol} (hP : IsCFComplete z P)
    (d : Bool) :
    (if d then 1 - z else z) ≤ cfAliceCheatingProb P d := by
  let S := CheatingAlice.honestWithPOVM P (POVM.const ())
  have hle : P.honestProb (some d) (some d) ≤ P.aliceCheatBobMarg S (some d) := by
    have hmarg : P.aliceCheatBobMarg S (some d) = ∑ a : Option Bool, P.honestProb a (some d) := by
      unfold TwoPartyProtocol.aliceCheatBobMarg
      rw [Fintype.sum_unique]
      rw [show S = CheatingAlice.ofFintype P P.A P.initA P.initA_norm P.unitaryA P.unitaryA_mem
          (POVM.const ()) from rfl, P.aliceCheatProb_ofFintype]
      change jointProb (M := P.M) (POVM.const ()) P.measB P.finalState () (some d) =
        ∑ a : Option Bool, jointProb (M := P.M) P.measA P.measB P.finalState a (some d)
      rw [sum_jointProb_left]
      have h1 := sum_jointProb_left (M := P.M) (POVM.const ()) P.measB P.finalState (some d)
      rwa [Fintype.sum_unique] at h1
    rw [hmarg]
    exact Finset.single_le_sum (fun a _ => P.honestProb_nonneg a (some d))
      (Finset.mem_univ (some d))
  have hval : P.honestProb (some d) (some d) = if d then 1 - z else z := by
    cases d
    · exact hP.1
    · exact hP.2
  rw [← hval]
  exact hle.trans (aliceCheatBobMarg_le_cfAliceCheatingProb P S d)

theorem cfBobCheatingProb_ge_honest {z : ℝ} {P : CFProtocol} (hP : IsCFComplete z P)
    (d : Bool) :
    (if d then 1 - z else z) ≤ cfBobCheatingProb P d := by
  let S := CheatingBob.honestWithPOVM P (POVM.const ())
  have hle : P.honestProb (some d) (some d) ≤ P.bobCheatAliceMarg S (some d) := by
    have hmarg : P.bobCheatAliceMarg S (some d) = ∑ b : Option Bool, P.honestProb (some d) b := by
      unfold TwoPartyProtocol.bobCheatAliceMarg
      rw [Fintype.sum_unique]
      rw [show S = CheatingBob.ofFintype P P.B P.initB P.initB_norm P.unitaryB P.unitaryB_mem
          (POVM.const ()) from rfl, P.bobCheatProb_ofFintype]
      change jointProb (M := P.M) P.measA (POVM.const ()) P.finalState (some d) () =
        ∑ b : Option Bool, jointProb (M := P.M) P.measA P.measB P.finalState (some d) b
      rw [sum_jointProb_right]
      have h1 := sum_jointProb_right (M := P.M) P.measA (POVM.const ()) P.finalState (some d)
      rwa [Fintype.sum_unique] at h1
    rw [hmarg]
    exact Finset.single_le_sum (fun b _ => P.honestProb_nonneg (some d) b)
      (Finset.mem_univ (some d))
  have hval : P.honestProb (some d) (some d) = if d then 1 - z else z := by
    cases d
    · exact hP.1
    · exact hP.2
  rw [← hval]
  exact hle.trans (bobCheatAliceMarg_le_cfBobCheatingProb P S d)

end CoinFlippingDefs

end Papers.arxiv_2507_04015
