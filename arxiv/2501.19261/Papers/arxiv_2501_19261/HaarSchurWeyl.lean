module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Papers.arxiv_2501_19261.StabilizerStates

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.RepresentationTheory.ClassicalGroups.Rational
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
import TauCeti.Topology.Instances.Matrix

/-!
# Permutation Operators, Schur–Weyl Unitary Commutant, and Exact Haar Pure-State Averages

This module establishes the permutation-operator representation $T_\pi$ on $k$-copy tensor spaces,
its cycle-trace formulas over any commutative semiring, the Schur–Weyl commutant characterization
for the diagonal action of $\mathrm{U}(m)$ on $(\mathbb{C}^m)^{\otimes k}$, the Hilbert–Schmidt
projection characterization of `Matrix.haarTensorTwirl`, and the exact $k$-copy Haar average of
a pure state density matrix.

## Main declarations

- `Papers.arxiv_2501_19261.permOp`: permutation operator $T_\pi$ acting on $k$-copy tensor
  indices $\mathrm{Fin}\,k \to m$.
- `Papers.arxiv_2501_19261.trace_permOp_mul_piKronecker`,
  `Papers.arxiv_2501_19261.trace_permOp_mul_piKronecker_prod`,
  `Papers.arxiv_2501_19261.sum_prod_perm_eq_prod_partition_trace_pow`,
  `Papers.arxiv_2501_19261.trace_permOp_mul_kroneckerPower_eq_prod_partition`,
  `Papers.arxiv_2501_19261.trace_permOp_eq_card_pow_parts_card`:
  entrywise, bipartite-factorization, and cycle-decomposition trace formulas for $T_\pi$.
- `Papers.arxiv_2501_19261.commute_forall_unitaryGroup_kroneckerPower_iff`:
  Schur–Weyl commutant theorem for $U^{\otimes k}$ over $\mathrm{U}(m)$.
- `Papers.arxiv_2501_19261.haarTensorTwirl_eq_of_mem_permOp_span_of_trace_eq`:
  Hilbert–Schmidt uniqueness criterion for `Matrix.haarTensorTwirl`.
- `Papers.arxiv_2501_19261.haarTensorTwirl_pureStateMatrix`,
  `Papers.arxiv_2501_19261.haarIntegral_trace_mul_kroneckerPower_pureState`:
  exact $k$-copy Haar pure-state average formula.
- `Papers.arxiv_2501_19261.exists_unitary_unitaryConj_eq`,
  `Papers.arxiv_2501_19261.haarIntegral_pureState_indep`:
  unitary transitivity on pure state density matrices and independence of the Haar pure-state
  expectation from the choice of fiducial pure state.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v1`):
  - Section 2, Eq. (1) (line 229): `exists_unitary_unitaryConj_eq`,
    `haarIntegral_pureState_indep`.
  - Appendix D, Eq. (59) (line 1427): `haarTensorTwirl_pureStateMatrix`,
    `haarIntegral_trace_mul_kroneckerPower_pureState`.
  - Appendix D, Eq. (61) (line 1436): `trace_permOp_mul_piKronecker`,
    `trace_permOp_mul_kroneckerPower_eq_prod_partition`.
  - Appendix E (line 1655): `trace_permOp_mul_piKronecker_prod`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-! ### Part 1: Permutation Operators $T_\pi$ and Algebraic Identities -/

/-- The permutation operator $T_\pi$ acting on $k$-copy tensor product indices
$\mathrm{Fin}\,k \to m$ by sending the basis vector $|u\rangle$ to $|u \circ \pi^{-1}\rangle$. -/
@[expose, nolint defsWithUnderscore]
def permOp (m : Type*) [DecidableEq m] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Matrix (Fin k → m) (Fin k → m) ℂ :=
  Matrix.of fun v u ↦ if (fun i ↦ u (π⁻¹ i)) = v then 1 else 0

/-- Entrywise evaluation of `permOp`. -/
@[simp, grind =]
lemma permOp_apply {m : Type*} [DecidableEq m] {k : ℕ} (π : Equiv.Perm (Fin k))
    (v u : Fin k → m) :
    permOp m π v u = if (fun i ↦ u (π⁻¹ i)) = v then 1 else 0 := by rfl

/-- The identity permutation acts as the identity matrix: $T_1 = I$. -/
@[simp]
theorem permOp_one {m : Type*} [DecidableEq m] {k : ℕ} :
    permOp m (1 : Equiv.Perm (Fin k)) = 1 := by
  ext v u
  simp [Matrix.one_apply, eq_comm]

/-- Permutation operators form a left group representation:
$T_{\sigma \tau} = T_\sigma T_\tau$. -/
theorem permOp_mul {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (σ τ : Equiv.Perm (Fin k)) :
    permOp m (σ * τ) = permOp m σ * permOp m τ := by
  ext v u
  simp only [permOp_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
  have hsum :
      ∑ w : Fin k → m, (if (fun i ↦ u (τ⁻¹ i)) = w then if (fun i ↦ w (σ⁻¹ i)) = v then (1 : ℂ)
        else 0 else 0) =
      if (fun i ↦ u (τ⁻¹ (σ⁻¹ i))) = v then 1 else 0 := by
    simp
  rw [hsum]
  simp [Equiv.Perm.mul_apply]

/-- The conjugate transpose of $T_\pi$ is $T_{\pi^{-1}}$. -/
@[simp]
theorem permOp_conjTranspose {m : Type*} [DecidableEq m] {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (permOp m π)ᴴ = permOp m π⁻¹ := by
  ext v u
  have heq : ((fun i ↦ v (π⁻¹ i)) = u) ↔ ((fun i ↦ u (π i)) = v) := by
    constructor
    · intro h
      funext i
      simpa using (congrFun h (π i)).symm
    · intro h
      funext i
      simpa using (congrFun h (π⁻¹ i)).symm
  simp only [Matrix.conjTranspose_apply, permOp_apply, apply_ite star, star_one, star_zero,
    inv_inv, heq]

/-- Every permutation operator $T_\pi$ is unitary. -/
theorem permOp_mem_unitaryGroup {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (π : Equiv.Perm (Fin k)) :
    permOp m π ∈ Matrix.unitaryGroup (Fin k → m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change permOp m π * (permOp m π)ᴴ = 1
  rw [permOp_conjTranspose, ← permOp_mul, mul_inv_cancel, permOp_one]

/-- `Matrix.piKronecker` of a constant matrix family equals `Matrix.kroneckerPower`. -/
theorem piKronecker_const_eq_kroneckerPower {m : Type*} {k : ℕ} (A : Matrix m m ℂ) :
    Matrix.piKronecker (fun _ : Fin k ↦ A) = A.kroneckerPower (Fin k) := by
  ext v u
  rw [Matrix.piKronecker_apply, Matrix.kroneckerPower_apply]

/-- Conjugating a tensor product $\bigotimes_i A_i$ by $T_\pi$ permutes its factors:
$T_\pi (\bigotimes_i A_i) = (\bigotimes_i A_{\pi^{-1} i}) T_\pi$. -/
theorem permOp_mul_piKronecker {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (A : Fin k → Matrix m m ℂ) :
    permOp m π * Matrix.piKronecker A =
      Matrix.piKronecker (fun i ↦ A (π⁻¹ i)) * permOp m π := by
  ext v u
  simp only [Matrix.mul_apply, permOp_apply, Matrix.piKronecker_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero]
  have hL :
      ∑ w : Fin k → m, (if (fun i ↦ w (π⁻¹ i)) = v then ∏ i : Fin k, A i (w i) (u i) else 0) =
        ∏ i : Fin k, A i (v (π i)) (u i) := by
    have hcond (w : Fin k → m) :
        ((fun i ↦ w (π⁻¹ i)) = v) ↔ w = fun i ↦ v (π i) := by
      constructor
      · intro h; funext i; simpa using congrFun h (π i)
      · intro h; subst h; funext i; simp
    simp_rw [hcond]
    simp
  have hR :
      ∑ w : Fin k → m,
          (if (fun i ↦ u (π⁻¹ i)) = w then ∏ i : Fin k, A (π⁻¹ i) (v i) (w i) else 0) =
        ∏ i : Fin k, A (π⁻¹ i) (v i) (u (π⁻¹ i)) := by
    simp
  rw [hL, hR]
  exact (Equiv.prod_comp π⁻¹ (fun i : Fin k ↦ A i (v (π i)) (u i))).symm.trans <|
    Finset.prod_congr rfl fun i _ ↦ by simp

/-- Every permutation operator $T_\pi$ commutes with every $k$-fold Kronecker power
$A^{\otimes k}$. -/
theorem commute_permOp_kroneckerPower {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (A : Matrix m m ℂ) :
    Commute (permOp m π) (A.kroneckerPower (Fin k)) := by
  change permOp m π * A.kroneckerPower (Fin k) = A.kroneckerPower (Fin k) * permOp m π
  rw [← piKronecker_const_eq_kroneckerPower]
  exact permOp_mul_piKronecker π (fun _ ↦ A)

/-- Entrywise trace formula for $T_\pi \bigotimes_{i=0}^{k-1} A_i$. -/
theorem trace_permOp_mul_piKronecker {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (A : Fin k → Matrix m m ℂ) :
    (permOp m π * Matrix.piKronecker A).trace =
      ∑ v : Fin k → m, ∏ i : Fin k, A i (v (π i)) (v i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, permOp_apply,
    Matrix.piKronecker_apply, ite_mul, one_mul, zero_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hcond (w : Fin k → m) :
      ((fun i ↦ w (π⁻¹ i)) = v) ↔ w = fun i ↦ v (π i) := by
    constructor
    · intro h; funext i; simpa using congrFun h (π i)
    · intro h; subst h; funext i; simp
  simp_rw [hcond]
  simp

/-- Tensor-factorization trace formula on a bipartite index space $m \times n$:
$\mathrm{Tr}(T_\pi^{A B} \bigotimes_i (A_i \otimes B_i)) =
\mathrm{Tr}(T_\pi^A \bigotimes_i A_i)\,\mathrm{Tr}(T_\pi^B \bigotimes_i B_i)$. -/
theorem trace_permOp_mul_piKronecker_prod {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {k : ℕ} (π : Equiv.Perm (Fin k))
    (A : Fin k → Matrix m m ℂ) (B : Fin k → Matrix n n ℂ) :
    (permOp (m × n) π * Matrix.piKronecker (fun i ↦ A i ⊗ₖ B i)).trace =
      (permOp m π * Matrix.piKronecker A).trace *
        (permOp n π * Matrix.piKronecker B).trace := by
  rw [trace_permOp_mul_piKronecker, trace_permOp_mul_piKronecker, trace_permOp_mul_piKronecker]
  let e : (Fin k → m × n) ≃ (Fin k → m) × (Fin k → n) :=
    { toFun := fun v ↦ (fun i ↦ (v i).1, fun i ↦ (v i).2)
      invFun := fun pq i ↦ (pq.1 i, pq.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _
    (fun pq : (Fin k → m) × (Fin k → n) ↦
      (∏ i : Fin k, A i (pq.1 (π i)) (pq.1 i)) * (∏ i : Fin k, B i (pq.2 (π i)) (pq.2 i)))
    (fun v ↦ by simp [e, Matrix.kroneckerMap_apply, Finset.prod_mul_distrib])]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Conjugation invariance of the trace $\mathrm{Tr}(T_\pi \bigotimes_i A_i)$ under $S_k$. -/
theorem trace_permOp_conj_mul_piKronecker {m : Type*} [Fintype m] [DecidableEq m] {k : ℕ}
    (σ π : Equiv.Perm (Fin k)) (A : Fin k → Matrix m m ℂ) :
    (permOp m (σ * π * σ⁻¹) * Matrix.piKronecker A).trace =
      (permOp m π * Matrix.piKronecker (fun i ↦ A (σ i))).trace := by
  have hstep :
      (permOp m (σ * π * σ⁻¹) * Matrix.piKronecker A).trace =
        (permOp m π * (permOp m σ⁻¹ * Matrix.piKronecker A * permOp m σ)).trace := by
    calc
      (permOp m (σ * π * σ⁻¹) * Matrix.piKronecker A).trace
          = (permOp m σ * (permOp m π * (permOp m σ⁻¹ * Matrix.piKronecker A))).trace := by
            rw [permOp_mul, permOp_mul]; simp only [mul_assoc]
      _ = ((permOp m π * (permOp m σ⁻¹ * Matrix.piKronecker A)) * permOp m σ).trace :=
            Matrix.trace_mul_comm _ _
      _ = (permOp m π * (permOp m σ⁻¹ * Matrix.piKronecker A * permOp m σ)).trace := by
            simp only [mul_assoc]
  rw [hstep, permOp_mul_piKronecker, mul_assoc, ← permOp_mul, inv_mul_cancel, permOp_one, mul_one]
  simp

/-! ### Part 2: Cycle-Trace Formula for Kronecker Powers over Any Commutative Semiring -/

private lemma trace_pow_eq_sum_cycle {R : Type*} [CommSemiring R] {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix m m R) :
    ∀ {r : ℕ} (hr : 0 < r),
      (A ^ r).trace =
        ∑ w : Fin r → m, ∏ j : Fin r,
          A (w ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩) (w j) := by
  have hpow : ∀ k : ℕ, ∀ x y : m,
      (A ^ (k + 1)) x y =
        ∑ f : Fin k → m,
          ∏ j : Fin (k + 1),
            A (if hj : j.1 = k then x else f ⟨j.1, by omega⟩)
              (if hj0 : j.1 = 0 then y else f ⟨j.1 - 1, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro x y
      simp
    | succ k ih =>
      intro x y
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih]
      let e : (Fin (k + 1) → m) ≃ m × (Fin k → m) :=
        { toFun := fun f ↦ (f (Fin.last k), fun i ↦ f i.castSucc)
          invFun := fun p i ↦ if hi : i.1 = k then p.1 else p.2 ⟨i.1, by omega⟩
          left_inv := fun f ↦ by
            funext i
            by_cases hi : i.1 = k
            · simp only [hi, ↓reduceDIte]
              exact congrArg f (Fin.ext hi.symm)
            · simp only [hi, ↓reduceDIte]
              rfl
          right_inv := fun ⟨z, g⟩ ↦ by
            ext
            · simp
            · rename_i i
              have hne : i.1 ≠ k := Nat.ne_of_lt i.2
              simp [hne] }
      let H : m × (Fin k → m) → R := fun p ↦
        A x p.1 * ∏ j : Fin (k + 1),
          A (if hj : j.1 = k then p.1 else p.2 ⟨j.1, by omega⟩)
            (if hj0 : j.1 = 0 then y else p.2 ⟨j.1 - 1, by omega⟩)
      have hLHS :
          ∑ z : m, A x z *
              ∑ f : Fin k → m, ∏ j : Fin (k + 1),
                A (if hj : j.1 = k then z else f ⟨j.1, by omega⟩)
                  (if hj0 : j.1 = 0 then y else f ⟨j.1 - 1, by omega⟩) =
            ∑ p : m × (Fin k → m), H p := by
        rw [Fintype.sum_prod_type H]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hLHS]
      refine Fintype.sum_equiv e.symm H
        (fun f : Fin (k + 1) → m ↦
          ∏ j : Fin (k + 2),
            A (if hj : j.1 = k + 1 then x else f ⟨j.1, by omega⟩)
              (if hj0 : j.1 = 0 then y else f ⟨j.1 - 1, by omega⟩)) ?_
      intro p
      dsimp only [H]
      conv_rhs => rw [Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · have hlast1 : (Fin.last (k + 1)).1 = k + 1 := rfl
        simp only [hlast1, ↓reduceDIte, Nat.add_sub_cancel, Nat.succ_ne_zero]
        simp [e]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hjne : j.1 ≠ k + 1 := by omega
        have hrow : (if hj : j.1 = k then p.1 else p.2 ⟨j.1, by omega⟩) =
            (if hj : (j.castSucc).1 = k + 1 then x else e.symm p ⟨(j.castSucc).1, by omega⟩) := by
          simp only [Fin.val_castSucc, hjne, ↓reduceDIte]; rfl
        have hcol : (if hj0 : j.1 = 0 then y else p.2 ⟨j.1 - 1, by omega⟩) =
            (if hj0 : (j.castSucc).1 = 0 then y else e.symm p ⟨(j.castSucc).1 - 1, by omega⟩) := by
          simp only [Fin.val_castSucc]; by_cases hj0 : j.1 = 0
          · simp only [hj0, ↓reduceDIte]
          · simp only [hj0, ↓reduceDIte, e, Equiv.coe_fn_symm_mk, show j.1 - 1 ≠ k by omega]
        rw [hrow, hcol]
  intro r hr
  cases r with
  | zero => omega
  | succ k =>
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hpow k]
    let e : m × (Fin k → m) ≃ (Fin (k + 1) → m) := Fin.consEquiv (fun _ ↦ m)
    let F : m × (Fin k → m) → R := fun p ↦
      ∏ j : Fin (k + 1),
        A (if hj : j.1 = k then p.1 else p.2 ⟨j.1, by omega⟩)
          (if hj0 : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩)
    change ∑ y : m, ∑ f : Fin k → m, F (y, f) = _
    rw [← Fintype.sum_prod_type F, Fintype.sum_equiv e F
      (fun w : Fin (k + 1) → m ↦
        ∏ j : Fin (k + 1), A (w ⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ hr⟩) (w j)) ?_]
    intro ⟨y, f⟩
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    · by_cases hjk : j.1 = k
      · simp only [hjk, ↓reduceDIte]
        have hfin : (⟨(k + 1) % (k + 1), Nat.mod_lt _ hr⟩ : Fin (k + 1)) = 0 :=
          Fin.ext (Nat.mod_self (k + 1))
        rw [hfin]
        rfl
      · simp only [hjk, ↓reduceDIte]
        have hlt : j.1 + 1 < k + 1 := by have := j.2; omega
        have hmod : (j.1 + 1) % (k + 1) = j.1 + 1 := Nat.mod_eq_of_lt hlt
        have hfin : (⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ hr⟩ : Fin (k + 1)) =
            (⟨j.1, by omega⟩ : Fin k).succ := Fin.ext (by simpa using hmod)
        rw [hfin]
        rfl
    · by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceDIte]
        have hfin : j = 0 := Fin.ext hj0
        conv_rhs => rw [hfin]
        rfl
      · simp only [hj0, ↓reduceDIte]
        have hfin : j = (⟨j.1 - 1, by have := j.2; omega⟩ : Fin k).succ :=
          Fin.ext (by dsimp; omega)
        conv_rhs => rw [hfin]
        rfl

private lemma sum_prod_cycle_eq_trace_pow {R : Type*} [CommSemiring R] {m α : Type*}
    [Fintype m] [DecidableEq m] [Fintype α] [DecidableEq α]
    (A : Matrix m m R) {σ : Equiv.Perm α} {c : Equiv.Perm α}
    (hc : c ∈ σ.cycleFactorsFinset) :
    ∑ v : c.support → m,
        ∏ i : c.support,
          A (v ⟨σ i.1, by
              have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
              rw [← h1.2 i.1 i.2]
              exact Equiv.Perm.apply_mem_support.mpr i.2⟩) (v i) =
      (A ^ c.support.card).trace := by
  have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  have hcyc : c.IsCycle := h1.1
  have hne : c.support.Nonempty := hcyc.nonempty_support
  obtain ⟨x₀, hx₀⟩ := hne
  set r := c.support.card
  have hr : 0 < r := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  have hord : orderOf c = r := hcyc.orderOf
  have hpow_mem (j : ℕ) : (c ^ j) x₀ ∈ c.support := by
    induction j with
    | zero => simpa using hx₀
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact Equiv.Perm.apply_mem_support.mpr ih
  let idxEquiv : Fin r ≃ c.support :=
    Equiv.ofBijective (fun j : Fin r ↦ ⟨(c ^ j.1) x₀, hpow_mem j.1⟩)
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by rw [Fintype.card_fin, Fintype.card_coe]⟩
        intro a b hab
        have hval : (c ^ a.1) x₀ = (c ^ b.1) x₀ := congrArg Subtype.val hab
        have hmul : (c ^ (a.1 : ℤ)) x₀ = (c ^ (b.1 : ℤ)) x₀ := by simpa using hval
        have hsub : (c ^ ((a.1 : ℤ) - (b.1 : ℤ))) x₀ = x₀ := by
          have h := congrArg (fun y ↦ (c ^ (b.1 : ℤ))⁻¹ y) hmul
          simp only [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h
          have heq : (c ^ (b.1 : ℤ))⁻¹ * c ^ (a.1 : ℤ) = c ^ ((a.1 : ℤ) - (b.1 : ℤ)) := by
            rw [← zpow_neg, ← zpow_add, add_comm, ← sub_eq_add_neg]
          rwa [heq] at h
        have hpow_eq_one : c ^ ((a.1 : ℤ) - (b.1 : ℤ)) = 1 := by
          ext y
          rw [Equiv.Perm.one_apply]
          by_cases hy : y ∈ c.support
          · obtain ⟨k, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp hx₀)
              (Equiv.Perm.mem_support.mp hy)
            rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
              Equiv.Perm.mul_apply, hsub]
          · have hcy : c y = y := Equiv.Perm.notMem_support.mp hy
            have hnat : ∀ n : ℕ, (c ^ n) y = y := by
              intro n; induction n with
              | zero => rfl
              | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hcy]
            have hinv : c⁻¹ y = y := by
              have := congrArg (fun z ↦ c⁻¹ z) hcy
              simpa using this.symm
            have hinv_nat : ∀ n : ℕ, (c⁻¹ ^ n) y = y := by
              intro n; induction n with
              | zero => rfl
              | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hinv]
            rcases Int.eq_nat_or_neg ((a.1 : ℤ) - (b.1 : ℤ)) with ⟨n, hn | hn⟩
            · rw [hn, zpow_natCast]; exact hnat n
            · rw [hn, zpow_neg, zpow_natCast, ← inv_pow]; exact hinv_nat n
        have hdiv0 : (orderOf c : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) :=
          orderOf_dvd_iff_zpow_eq_one.mpr hpow_eq_one
        have hdiv : (r : ℤ) ∣ ((a.1 : ℤ) - (b.1 : ℤ)) := by
          simpa [hord] using hdiv0
        have hab_eq : a.1 = b.1 := by
          obtain ⟨t, ht⟩ := hdiv
          have ha : (a.1 : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr a.2
          have hb : (b.1 : ℤ) < (r : ℤ) := Int.ofNat_lt.mpr b.2
          have ht0 : t = 0 := by nlinarith
          rw [ht0, mul_zero] at ht
          omega
        exact Fin.ext hab_eq)
  rw [trace_pow_eq_sum_cycle A hr]
  refine Fintype.sum_equiv (Equiv.arrowCongr idxEquiv (Equiv.refl m)).symm _
    (fun w : Fin r → m ↦ ∏ j : Fin r, A (w ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩) (w j)) ?_
  intro v
  refine Fintype.prod_equiv idxEquiv.symm _
    (fun j : Fin r ↦
      A (((Equiv.arrowCongr idxEquiv (Equiv.refl m)).symm v) ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩)
        (((Equiv.arrowCongr idxEquiv (Equiv.refl m)).symm v) j)) ?_
  intro i
  set j := idxEquiv.symm i
  have hj : idxEquiv j = i := idxEquiv.apply_symm_apply i
  have hnext :
      (⟨σ i.1, by rw [← h1.2 i.1 i.2]; exact Equiv.Perm.apply_mem_support.mpr i.2⟩ : c.support) =
        idxEquiv ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩ := by
    apply Subtype.ext
    have hi : i.1 = (c ^ j.1) x₀ := congrArg Subtype.val hj.symm
    change σ i.1 = (c ^ ((j.1 + 1) % r)) x₀
    rw [← h1.2 i.1 i.2, hi, ← Equiv.Perm.mul_apply, ← pow_succ']
    have hpow_mod : c ^ (j.1 + 1) = c ^ ((j.1 + 1) % r) := by
      simpa [hord] using (pow_mod_orderOf c (j.1 + 1)).symm
    rw [hpow_mod]
  rw [hnext]
  change A (v (idxEquiv ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩)) (v i) =
    A (v (idxEquiv ⟨(j.1 + 1) % r, Nat.mod_lt _ hr⟩)) (v (idxEquiv j))
  rw [hj]

/-- Cycle-trace formula for a $k$-fold Kronecker power over any commutative semiring $R$:
$\sum_{v : \alpha \to m} \prod_{i : \alpha} A_{v(\pi(i)), v(i)} =
\prod_{r \in \pi.\mathrm{partition}.\mathrm{parts}} \mathrm{Tr}(A^r)$. -/
theorem sum_prod_perm_eq_prod_partition_trace_pow {R : Type*} [CommSemiring R]
    {m α : Type*} [Fintype m] [DecidableEq m] [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (A : Matrix m m R) :
    ∑ v : α → m, ∏ i : α, A (v (π i)) (v i) =
      (π.partition.parts.map fun r ↦ (A ^ r).trace).prod := by
  have hparts :
      (π.partition.parts.map fun r ↦ (A ^ r).trace).prod =
        (∏ c ∈ π.cycleFactorsFinset, (A ^ c.support.card).trace) *
          (A.trace) ^ (Fintype.card α - π.support.card) := by
    rw [Equiv.Perm.parts_partition, Multiset.map_add, Multiset.prod_add,
      Equiv.Perm.cycleType_def, Multiset.map_map, Multiset.map_replicate, Multiset.prod_replicate,
      pow_one]
    rfl
  rw [hparts]
  let splitEquiv : (α → m) ≃
      ((c : π.cycleFactorsFinset) → c.1.support → m) × ({i : α // i ∉ π.support} → m) :=
    { toFun := fun v ↦ (fun c x ↦ v x.1, fun x ↦ v x.1)
      invFun := fun p i ↦
        if hi : i ∈ π.support then
          p.1 ⟨π.cycleOf i, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
            ⟨i, Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl _ _, hi⟩⟩
        else p.2 ⟨i, hi⟩
      left_inv := fun v ↦ by
        funext i
        dsimp only
        split_ifs <;> rfl
      right_inv := fun ⟨f, g⟩ ↦ by
        refine Prod.ext (funext fun c ↦ funext fun x ↦ ?_) (funext fun x ↦ ?_)
        · have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
          have hmem : x.1 ∈ π.support := by
            rw [Equiv.Perm.mem_support, ← h1.2 x.1 x.2]
            exact Equiv.Perm.mem_support.mp x.2
          dsimp only
          simp only [hmem, ↓reduceDIte]
          have hceq :
              c = ⟨π.cycleOf x.1, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hmem⟩ :=
            Subtype.ext <|
              (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff π c.1 c.2 x.1).mpr x.2
          have hcast : ∀ (c₁ c₂ : π.cycleFactorsFinset) (h : c₁ = c₂) (y : α)
              (h₁ : y ∈ c₁.1.support) (h₂ : y ∈ c₂.1.support),
              f c₂ ⟨y, h₂⟩ = f c₁ ⟨y, h₁⟩ := by
            rintro c₁ _ rfl y h₁ h₂
            rfl
          exact hcast c ⟨π.cycleOf x.1, _⟩ hceq x.1 x.2 _
        · dsimp only
          simp only [x.2, ↓reduceDIte] }
  have hprod_split (v : α → m) :
      ∏ i : α, A (v (π i)) (v i) =
        (∏ c : π.cycleFactorsFinset,
          ∏ x : c.1.support,
            A (v (π x.1)) (v x.1)) *
        (∏ x : {i : α // i ∉ π.support}, A (v x.1) (v x.1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : α ↦ i ∈ π.support)]
    congr 1
    · have hsupp : Finset.univ.filter (fun i : α ↦ i ∈ π.support) = π.support := by
        ext i; simp
      rw [hsupp]
      have hdisj :
          π.support = π.cycleFactorsFinset.biUnion (fun c ↦ c.support) := by
        ext i
        simp only [Finset.mem_biUnion]
        constructor
        · intro hi
          exact ⟨π.cycleOf i, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi,
            Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl _ _, hi⟩⟩
        · rintro ⟨c, hc, hic⟩
          have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
          rw [Equiv.Perm.mem_support, ← h1.2 i hic]
          exact Equiv.Perm.mem_support.mp hic
      rw [hdisj, Finset.prod_biUnion]
      · rw [← Finset.prod_coe_sort π.cycleFactorsFinset]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        exact (Finset.prod_coe_sort c.1.support (fun i ↦ A (v (π i)) (v i))).symm
      · intro c₁ hc₁ c₂ hc₂ hne
        exact (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hne).disjoint_support
    · refine (Finset.prod_subtype (Finset.univ.filter (fun i : α ↦ i ∉ π.support))
        (p := fun i : α ↦ i ∉ π.support) (F := inferInstance) (fun i ↦ by simp)
        (fun i ↦ A (v (π i)) (v i))).trans ?_
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [Equiv.Perm.notMem_support.mp x.2]
  simp_rw [hprod_split]
  let fc : (c : π.cycleFactorsFinset) → (c.1.support → m) → R := fun c v ↦
    ∏ x : c.1.support,
      A (v ⟨π x.1, by
        have h1 := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2
        rw [← h1.2 x.1 x.2]
        exact Equiv.Perm.apply_mem_support.mpr x.2⟩) (v x)
  let fn : {i : α // i ∉ π.support} → m → R := fun _ x ↦ A x x
  let G : ((c : π.cycleFactorsFinset) → c.1.support → m) × ({i : α // i ∉ π.support} → m) → R :=
    fun p ↦ (∏ c : π.cycleFactorsFinset, fc c (p.1 c)) *
      (∏ x : {i : α // i ∉ π.support}, fn x (p.2 x))
  have hsum_eq :
      ∑ v : α → m,
        (∏ c : π.cycleFactorsFinset, ∏ x : c.1.support, A (v (π x.1)) (v x.1)) *
          ∏ x : {i : α // i ∉ π.support}, A (v x.1) (v x.1) =
      ∑ p, G p :=
    Fintype.sum_equiv splitEquiv _ G (fun _ ↦ rfl)
  rw [hsum_eq, Fintype.sum_prod_type G]
  dsimp only [G]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · rw [← Fintype.prod_sum fc, ← Finset.prod_coe_sort π.cycleFactorsFinset]
    refine Finset.prod_congr rfl fun c _ ↦ sum_prod_cycle_eq_trace_pow A c.2
  · rw [← Fintype.prod_sum fn]
    have hcard : Fintype.card {i : α // i ∉ π.support} = Fintype.card α - π.support.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    simp only [fn, Finset.prod_const, Finset.card_univ, hcard]
    rfl

/-- Cycle-trace formula for $T_\pi A^{\otimes k}$ over $\mathbb{C}$:
$\mathrm{Tr}(T_\pi A^{\otimes k}) = \prod_{r \in \pi.\mathrm{partition}.\mathrm{parts}}
\mathrm{Tr}(A^r)$. -/
theorem trace_permOp_mul_kroneckerPower_eq_prod_partition {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (π : Equiv.Perm (Fin k)) (A : Matrix m m ℂ) :
    (permOp m π * A.kroneckerPower (Fin k)).trace =
      (π.partition.parts.map fun r ↦ (A ^ r).trace).prod := by
  rw [← piKronecker_const_eq_kroneckerPower, trace_permOp_mul_piKronecker]
  exact sum_prod_perm_eq_prod_partition_trace_pow π A

/-- The trace of a permutation operator $T_\pi$ on $(\mathbb{C}^m)^{\otimes k}$ equals
$|m|^{\text{number of cycles of }\pi}$. -/
theorem trace_permOp_eq_card_pow_parts_card {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (π : Equiv.Perm (Fin k)) :
    (permOp m π).trace = (Fintype.card m : ℂ) ^ π.partition.parts.card := by
  have h := trace_permOp_mul_kroneckerPower_eq_prod_partition π (1 : Matrix m m ℂ)
  rw [Matrix.kroneckerPower_one, mul_one] at h
  rw [h]
  have hmap :
      (π.partition.parts.map fun r ↦ ((1 : Matrix m m ℂ) ^ r).trace) =
        Multiset.replicate π.partition.parts.card (Fintype.card m : ℂ) := by
    simp [Matrix.trace_one]
  rw [hmap, Multiset.prod_replicate]

/-- For every pure state density matrix $\rho$ and every permutation $\pi \in S_k$,
$\mathrm{Tr}(T_\pi \rho^{\otimes k}) = 1$. -/
theorem trace_permOp_mul_pureState_kroneckerPower {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (π : Equiv.Perm (Fin k)) {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) :
    (permOp m π * ρ.kroneckerPower (Fin k)).trace = 1 := by
  rw [trace_permOp_mul_kroneckerPower_eq_prod_partition]
  have hpow : ∀ r ∈ π.partition.parts, (ρ ^ r).trace = 1 := by
    intro r hr
    have hrpos : 0 < r := π.partition.parts_pos hr
    have hidem : ∀ n : ℕ, 0 < n → ρ ^ n = ρ := by
      intro n hn
      cases n with
      | zero => omega
      | succ n =>
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih (by omega), hρ.2.1]
    rw [hidem r hrpos, hρ.2.2]
  have hmap : π.partition.parts.map (fun r ↦ (ρ ^ r).trace) =
      Multiset.replicate π.partition.parts.card (1 : ℂ) := by
    rw [Multiset.eq_replicate]
    refine ⟨by simp, ?_⟩
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
    exact hpow r hr
  rw [hmap, Multiset.prod_replicate, one_pow]

/-! ### Part 3: Schur–Weyl Commutant Theorem for $\mathrm{U}(m)$ via TauCeti -/

private lemma reindex_mul_eq {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix m m ℂ) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm

private lemma reindex_sum_eq {m n ι : Type*} (e : m ≃ n) (s : Finset ι)
    (f : ι → Matrix m m ℂ) :
    (∑ i ∈ s, f i).reindex e e = ∑ i ∈ s, (f i).reindex e e := by
  ext a b
  simp [Matrix.reindex_apply, Matrix.sum_apply]

private lemma reindex_smul_eq {m n : Type*} (e : m ≃ n) (c : ℂ) (A : Matrix m m ℂ) :
    (c • A).reindex e e = c • A.reindex e e := by
  ext a b
  simp [Matrix.reindex_apply]

private theorem commute_forall_unitaryGroup_kroneckerPower_iff_fin {d k : ℕ}
    (A : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) :
    (∀ U : Matrix.unitaryGroup (Fin d) ℂ, Commute A (U.1.kroneckerPower (Fin k))) ↔
      ∃ c : Equiv.Perm (Fin k) → ℂ, A = ∑ π : Equiv.Perm (Fin k), c π • permOp (Fin d) π := by
  constructor
  · intro hA
    let b := TauCeti.tensorPowerBasis ℂ d k
    let x : Module.End ℂ (PiTensorProduct ℂ fun _ : Fin k ↦ Fin d → ℂ) :=
      (LinearMap.toMatrix b b).symm A
    have hbx : LinearMap.toMatrix b b x = A := (LinearMap.toMatrix b b).apply_symm_apply A
    have hunitary :
        Representation.IsIntertwiningMap
          ((TauCeti.tensorPowerRep ℂ d k).comp
            (Unitary.toUnits : Matrix.unitaryGroup (Fin d) ℂ →* GL (Fin d) ℂ))
          ((TauCeti.tensorPowerRep ℂ d k).comp Unitary.toUnits) x := by
      refine ⟨fun U v ↦ ?_⟩
      have hcomm : Commute x (TauCeti.tensorPowerRep ℂ d k (Unitary.toUnits U)) := by
        apply (LinearMap.toMatrix b b).injective
        change LinearMap.toMatrix b b (x * TauCeti.tensorPowerRep ℂ d k (Unitary.toUnits U)) =
          LinearMap.toMatrix b b (TauCeti.tensorPowerRep ℂ d k (Unitary.toUnits U) * x)
        rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, hbx]
        have hmat :
            LinearMap.toMatrix b b (TauCeti.tensorPowerRep ℂ d k (Unitary.toUnits U)) =
              U.1.kroneckerPower (Fin k) := by
          simpa [b, TauCeti.tensorPowerRep, TauCeti.stdRep_apply] using
            Matrix.toMatrix_piTensorProductMap_tensorPowerBasis (R := ℂ) (d := k) U.1
        rw [hmat]
        exact hA U
      exact LinearMap.congr_fun hcomm v
    have hrat := (TauCeti.isPolynomialRep_tensorPowerRep (n := d) (d := k)).isRationalRep
    have hGL := hrat.isIntertwiningMap_of_comp_toUnits hrat hunitary
    have hcommGL : ∀ g : GL (Fin d) ℂ, Commute x (TauCeti.tensorPowerRep ℂ d k g) := by
      intro g
      exact LinearMap.ext fun v ↦ hGL.isIntertwining g v
    have _ : NeZero (k.factorial : ℂ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)⟩
    have hmem := (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep
      (k := ℂ) (n := d) (d := k) x).mpr hcommGL
    rcases hmem with ⟨a, ha⟩
    change (TauCeti.permTensorActionAlgHom ℂ d k) a = x at ha
    refine ⟨fun π ↦ a.coeff π, ?_⟩
    rw [← hbx, ← ha, TauCeti.permTensorActionAlgHom_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [map_smul]
    congr 1
    ext v u
    rw [LinearMap.toMatrix_apply, TauCeti.permTensorAction_tensorPowerBasis, b.repr_self,
      Finsupp.single_apply, permOp_apply]
    rfl
  · rintro ⟨c, rfl⟩ U
    change (∑ π : Equiv.Perm (Fin k), c π • permOp (Fin d) π) * U.1.kroneckerPower (Fin k) =
      U.1.kroneckerPower (Fin k) * (∑ π : Equiv.Perm (Fin k), c π • permOp (Fin d) π)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, commute_permOp_kroneckerPower π U.1]

/-- **Schur–Weyl commutant theorem for the unitary group $\mathrm{U}(m)$:**
a matrix $A$ on $(\mathbb{C}^m)^{\otimes k}$ commutes with $U^{\otimes k}$ for every
$U \in \mathrm{U}(m)$ if and only if $A$ is a $\mathbb{C}$-linear combination of the
permutation operators $T_\pi$ ($\pi \in S_k$). -/
theorem commute_forall_unitaryGroup_kroneckerPower_iff {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (A : Matrix (Fin k → m) (Fin k → m) ℂ) :
    (∀ U : Matrix.unitaryGroup m ℂ, Commute A (U.1.kroneckerPower (Fin k))) ↔
      ∃ c : Equiv.Perm (Fin k) → ℂ, A = ∑ π : Equiv.Perm (Fin k), c π • permOp m π := by
  let e : m ≃ Fin (Fintype.card m) := Fintype.equivFin m
  let ek : (Fin k → m) ≃ (Fin k → Fin (Fintype.card m)) := Equiv.piCongrRight fun _ ↦ e
  let A' : Matrix (Fin k → Fin (Fintype.card m)) (Fin k → Fin (Fintype.card m)) ℂ :=
    A.reindex ek ek
  have hperm (π : Equiv.Perm (Fin k)) :
      (permOp m π).reindex ek ek = permOp (Fin (Fintype.card m)) π := by
    ext v u
    have hek_v : ek.symm v = fun i ↦ e.symm (v i) := rfl
    have hek_u : ek.symm u = fun i ↦ e.symm (u i) := rfl
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, permOp_apply, hek_v, hek_u]
    have hiff :
        ((fun i ↦ e.symm (u (π⁻¹ i))) = fun i ↦ e.symm (v i)) ↔ ((fun i ↦ u (π⁻¹ i)) = v) := by
      constructor
      · intro h; funext i; exact e.symm.injective (congrFun h i)
      · intro h; funext i; exact congrArg e.symm (congrFun h i)
    simp only [hiff]
  constructor
  · intro hA
    have hA' : ∀ V : Matrix.unitaryGroup (Fin (Fintype.card m)) ℂ,
        Commute A' (V.1.kroneckerPower (Fin k)) := by
      intro V
      let Umat : Matrix m m ℂ := V.1.reindex e.symm e.symm
      have hUmem : Umat ∈ Matrix.unitaryGroup m ℂ := by
        rw [Matrix.mem_unitaryGroup_iff]
        have hV := Matrix.mem_unitaryGroup_iff.mp V.2
        change Umat * Umatᴴ = 1
        have h1 : Umatᴴ = V.1ᴴ.reindex e.symm e.symm := by
          ext i j; simp [Umat, Matrix.reindex_apply]
        rw [h1, ← reindex_mul_eq, show V.1 * V.1ᴴ = 1 from hV]
        ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
      have hUcomm := hA ⟨Umat, hUmem⟩
      have hkp : (Umat.kroneckerPower (Fin k)).reindex ek ek = V.1.kroneckerPower (Fin k) := by
        ext v u
        simp [Umat, ek, Matrix.reindex_apply, Matrix.kroneckerPower_apply]
      change A' * V.1.kroneckerPower (Fin k) = V.1.kroneckerPower (Fin k) * A'
      rw [← hkp]
      change A.reindex ek ek * (Umat.kroneckerPower (Fin k)).reindex ek ek =
        (Umat.kroneckerPower (Fin k)).reindex ek ek * A.reindex ek ek
      rw [← reindex_mul_eq, ← reindex_mul_eq, hUcomm.eq]
    obtain ⟨c, hc⟩ := (commute_forall_unitaryGroup_kroneckerPower_iff_fin A').mp hA'
    refine ⟨c, ?_⟩
    apply (Matrix.reindex ek ek).injective
    rw [show Matrix.reindex ek ek A = A' from rfl, hc, reindex_sum_eq]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [reindex_smul_eq, hperm]
  · rintro ⟨c, rfl⟩ U
    change (∑ π : Equiv.Perm (Fin k), c π • permOp m π) * U.1.kroneckerPower (Fin k) =
      U.1.kroneckerPower (Fin k) * (∑ π : Equiv.Perm (Fin k), c π • permOp m π)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, commute_permOp_kroneckerPower π U.1]

/-! ### Part 4: Hilbert–Schmidt Characterization of `Matrix.haarTensorTwirl` -/

private noncomputable def traceMulLeftCLM {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ (X * M).trace
      map_add' := fun A B ↦ by rw [mul_add, Matrix.trace_add]
      map_smul' := fun c A ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }
    ((Fintype.card n : ℝ) * ‖X‖) fun M ↦ by
      change ‖(X * M).trace‖ ≤ ((Fintype.card n : ℝ) * ‖X‖) * ‖M‖
      calc
        ‖(X * M).trace‖ ≤ (Fintype.card n : ℝ) * ‖X * M‖ :=
          Matrix.norm_trace_le_card_mul_l2_opNorm (X * M)
        _ ≤ (Fintype.card n : ℝ) * (‖X‖ * ‖M‖) :=
          mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul X M) (Nat.cast_nonneg _)
        _ = ((Fintype.card n : ℝ) * ‖X‖) * ‖M‖ := by ring

/-- For any matrix $X$ commuting with all $U^{\otimes k}$ ($U \in \mathrm{U}(m)$),
$\mathrm{Tr}(X \cdot \mathrm{haarTensorTwirl}\,k\,O) = \mathrm{Tr}(X O)$. -/
theorem trace_mul_haarTensorTwirl_of_commute {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} {X : Matrix (Fin k → m) (Fin k → m) ℂ}
    (hX : ∀ U : Matrix.unitaryGroup m ℂ, Commute X (U.1.kroneckerPower (Fin k)))
    (O : Matrix (Fin k → m) (Fin k → m) ℂ) :
    (X * Matrix.haarTensorTwirl k O).trace = (X * O).trace := by
  let Lc := traceMulLeftCLM X
  have hcomm := Lc.integral_comp_comm (Matrix.integrable_unitaryGroup_piKronecker_conj k O)
  rw [Matrix.haarTensorTwirl_def]
  change Lc (∫ U : Matrix.unitaryGroup m ℂ,
      Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix m m ℂ)) * O *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix m m ℂ)))ᴴ
      ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) = (X * O).trace
  rw [← hcomm]
  have hconst : ∀ U : Matrix.unitaryGroup m ℂ,
      Lc (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix m m ℂ)) * O *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix m m ℂ)))ᴴ) = (X * O).trace := by
    intro U
    let P := Matrix.piKronecker (fun _ : Fin k ↦ U.1)
    change (X * (P * O * Pᴴ)).trace = (X * O).trace
    have hUunit : Pᴴ * P = 1 := by
      dsimp [P]; rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
      have h1 : (fun _ : Fin k ↦ U.1ᴴ * U.1) = fun _ : Fin k ↦ (1 : Matrix m m ℂ) := by
        funext _; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [h1, Matrix.piKronecker_one]
    have hXP : X * P = P * X := by
      dsimp [P]; rw [piKronecker_const_eq_kroneckerPower, (hX U).eq]
    calc (X * (P * O * Pᴴ)).trace = ((X * P * O) * Pᴴ).trace := by simp only [mul_assoc]
      _ = (Pᴴ * (X * P * O)).trace := Matrix.trace_mul_comm _ _
      _ = ((Pᴴ * P) * X * O).trace := by rw [hXP]; simp only [mul_assoc]
      _ = (X * O).trace := by rw [hUunit, one_mul]
  simp_rw [hconst]; simp [MeasureTheory.integral_const]

/-- **Hilbert–Schmidt uniqueness criterion for `Matrix.haarTensorTwirl`:**
if $R = \sum_{\pi \in S_k} c_\pi T_\pi$ has the same permutation traces
$\mathrm{Tr}(T_\sigma R) = \mathrm{Tr}(T_\sigma O)$ for all $\sigma \in S_k$, then
$\mathrm{haarTensorTwirl}\,k\,O = R$. This holds even when $\{T_\pi\}$ is linearly dependent
(e.g. $d < k$). -/
theorem haarTensorTwirl_eq_of_mem_permOp_span_of_trace_eq {m : Type*} [Fintype m] [DecidableEq m]
    {k : ℕ} (O : Matrix (Fin k → m) (Fin k → m) ℂ) (c : Equiv.Perm (Fin k) → ℂ)
    (htr : ∀ σ : Equiv.Perm (Fin k),
      (permOp m σ * ∑ π : Equiv.Perm (Fin k), c π • permOp m π).trace =
        (permOp m σ * O).trace) :
    Matrix.haarTensorTwirl k O = ∑ π : Equiv.Perm (Fin k), c π • permOp m π := by
  let R := ∑ π : Equiv.Perm (Fin k), c π • permOp m π
  let D := Matrix.haarTensorTwirl k O - R
  have hDcomm : ∀ U : Matrix.unitaryGroup m ℂ, Commute D (U.1.kroneckerPower (Fin k)) := by
    intro U
    have hT : Commute (Matrix.haarTensorTwirl k O) (U.1.kroneckerPower (Fin k)) := by
      let P := Matrix.piKronecker (fun _ : Fin k ↦ U.1)
      have hconj : P * Matrix.haarTensorTwirl k O * Pᴴ = Matrix.haarTensorTwirl k O :=
        Matrix.unitary_piKronecker_conj_haarTensorTwirl k O U
      have hUunit : Pᴴ * P = 1 := by
        dsimp [P]; rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
        have h1 : (fun _ : Fin k ↦ U.1ᴴ * U.1) = fun _ : Fin k ↦ (1 : Matrix m m ℂ) := by
          funext _; simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
        rw [h1, Matrix.piKronecker_one]
      change Matrix.haarTensorTwirl k O * U.1.kroneckerPower (Fin k) =
        U.1.kroneckerPower (Fin k) * Matrix.haarTensorTwirl k O
      rw [← piKronecker_const_eq_kroneckerPower]
      change Matrix.haarTensorTwirl k O * P = P * Matrix.haarTensorTwirl k O
      calc Matrix.haarTensorTwirl k O * P = (P * Matrix.haarTensorTwirl k O * Pᴴ) * P := by
            rw [hconj]
        _ = P * Matrix.haarTensorTwirl k O * (Pᴴ * P) := by simp only [mul_assoc]
        _ = P * Matrix.haarTensorTwirl k O := by rw [hUunit, mul_one]
    have hR : Commute R (U.1.kroneckerPower (Fin k)) :=
      (commute_forall_unitaryGroup_kroneckerPower_iff R).mpr ⟨c, rfl⟩ U
    exact hT.sub_left hR
  obtain ⟨d, hd⟩ := (commute_forall_unitaryGroup_kroneckerPower_iff D).mp hDcomm
  have htrD : ∀ σ : Equiv.Perm (Fin k), (permOp m σ * D).trace = 0 := by
    intro σ
    dsimp [D]
    rw [mul_sub, Matrix.trace_sub,
      trace_mul_haarTensorTwirl_of_commute (fun U ↦ commute_permOp_kroneckerPower σ U.1),
      htr σ, sub_self]
  have hnorm : (Dᴴ * D).trace = 0 := by
    have hDadj : Dᴴ = ∑ σ : Equiv.Perm (Fin k), star (d σ) • permOp m σ⁻¹ := by
      rw [hd, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Matrix.conjTranspose_smul, permOp_conjTranspose]
    rw [hDadj, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [smul_mul_assoc, Matrix.trace_smul, htrD σ⁻¹, smul_zero]
  have hD0 : D = 0 :=
    eq_zero_of_trace_conjTranspose_mul_self_re_eq_zero (by rw [hnorm, Complex.zero_re])
  exact sub_eq_zero.mp hD0

/-! ### Part 5: Exact $k$-Copy Haar Pure-State Average (Eq. 59) -/

private lemma multichoose_mul_factorial_eq_prod_range (d k : ℕ) :
    d.multichoose k * Nat.factorial k = ∏ i ∈ Finset.range k, (d + i) := by
  cases d with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have hprod : ∏ i ∈ Finset.range (k + 1), (0 + i) = 0 :=
        Finset.prod_eq_zero (i := 0) (by simp) (by simp)
      rw [hprod, Nat.multichoose_zero_succ, zero_mul]
  | succ d =>
    rw [← Nat.ascFactorial_eq_prod_range, Nat.multichoose_eq]
    have h1 : (d + 1 + k - 1) = d + k := by omega
    rw [h1]
    have h2 : (d + k).choose k * Nat.factorial k = (d + k).descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    rw [h2]
    clear h1 h2
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.ascFactorial_succ, ← add_assoc, Nat.succ_descFactorial_succ, ih]
      ring

private lemma trace_sum_permOp_eq_prod_range (m : Type*) [Fintype m] [DecidableEq m] (k : ℕ) :
    (∑ π : Equiv.Perm (Fin k), permOp m π).trace =
      ∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i) := by
  classical
  let _ : MulAction (Equiv.Perm (Fin k)) (Fin k → m) :=
    { smul := fun π v i ↦ v (π⁻¹ i)
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have htr :
      (∑ π : Equiv.Perm (Fin k), permOp m π).trace =
        ((∑ π : Equiv.Perm (Fin k), Fintype.card (MulAction.fixedBy (Fin k → m) π) : ℕ) : ℂ) := by
    rw [Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, permOp_apply, Fintype.card_subtype]
    rw [Finset.sum_boole]
    congr 1
  rw [htr, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_perm,
    Fintype.card_fin]
  have horb :
      Fintype.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Fin k → m)) =
        Fintype.card (Sym m k) := by
    let toSym : (Fin k → m) → Sym m k := fun v ↦ ⟨↑(List.ofFn v), by simp⟩
    have hrespect : ∀ (v₁ v₂ : Fin k → m),
        (MulAction.orbitRel (Equiv.Perm (Fin k)) (Fin k → m)) v₁ v₂ → toSym v₁ = toSym v₂ := by
      rintro v₁ v₂ ⟨π, rfl⟩
      apply Subtype.ext
      change (↑(List.ofFn (fun i ↦ v₂ (π⁻¹ i))) : Multiset m) = ↑(List.ofFn v₂)
      rw [Multiset.coe_eq_coe]
      exact Equiv.Perm.ofFn_comp_perm π⁻¹ v₂
    let f : MulAction.orbitRel.Quotient (Equiv.Perm (Fin k)) (Fin k → m) → Sym m k :=
      Quotient.lift toSym hrespect
    refine Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h v₁ =>
      induction q₂ using Quotient.inductionOn with | h v₂ =>
      have hperm : List.Perm (List.ofFn v₁) (List.ofFn v₂) :=
        Multiset.coe_eq_coe.mp (congrArg Subtype.val hq)
      have hcount : ∀ x : m, (Finset.univ.filter fun i ↦ v₁ i = x).card =
          (Finset.univ.filter fun i ↦ v₂ i = x).card := by
        intro x
        have hc := hperm.count_eq x
        have hL : ∀ {n : ℕ} (v : Fin n → m),
            List.count x (List.ofFn v) = (Finset.univ.filter fun i ↦ v i = x).card := by
          intro n
          induction n with
          | zero => intro v; simp
          | succ n ih =>
            intro v
            rw [List.ofFn_succ, List.count_cons, ih (fun i ↦ v i.succ), Finset.card_filter,
              Finset.card_filter, Fin.sum_univ_succ]
            by_cases h0 : v 0 = x
            · simp [h0, add_comm]
            · simp [h0]
        rw [← hL v₁, ← hL v₂, hc]
      have hex : ∀ x : m,
          Nonempty ({i : Fin k // v₁ i = x} ≃ {i : Fin k // v₂ i = x}) := fun x ↦
        Fintype.card_eq.mp (by simpa [Fintype.card_subtype] using hcount x)
      let eFiber : ∀ x : m, {i : Fin k // v₁ i = x} ≃ {i : Fin k // v₂ i = x} :=
        fun x ↦ Classical.choice (hex x)
      have hcast_symm : ∀ (x y : m) (hxy : x = y) (j : Fin k)
          (hx : v₂ j = x) (hy : v₂ j = y),
          ((eFiber x).symm ⟨j, hx⟩).1 = ((eFiber y).symm ⟨j, hy⟩).1 := by
        rintro x _ rfl j hx hy; rfl
      have hcast_fwd : ∀ (x y : m) (hxy : x = y) (i : Fin k)
          (hx : v₁ i = x) (hy : v₁ i = y),
          (eFiber x ⟨i, hx⟩).1 = (eFiber y ⟨i, hy⟩).1 := by
        rintro x _ rfl i hx hy; rfl
      let τ : Equiv.Perm (Fin k) :=
        { toFun := fun i ↦ (eFiber (v₁ i) ⟨i, rfl⟩).1
          invFun := fun j ↦ ((eFiber (v₂ j)).symm ⟨j, rfl⟩).1
          left_inv := fun i ↦ by
            dsimp only
            have h2 : v₂ (eFiber (v₁ i) ⟨i, rfl⟩).1 = v₁ i := (eFiber (v₁ i) ⟨i, rfl⟩).2
            rw [hcast_symm (v₂ (eFiber (v₁ i) ⟨i, rfl⟩).1) (v₁ i) h2 _ rfl h2]
            change ((eFiber (v₁ i)).symm (eFiber (v₁ i) ⟨i, rfl⟩)).1 = i
            rw [Equiv.symm_apply_apply]
          right_inv := fun j ↦ by
            dsimp only
            have h1 : v₁ ((eFiber (v₂ j)).symm ⟨j, rfl⟩).1 = v₂ j :=
              ((eFiber (v₂ j)).symm ⟨j, rfl⟩).2
            rw [hcast_fwd (v₁ ((eFiber (v₂ j)).symm ⟨j, rfl⟩).1) (v₂ j) h1 _ rfl h1]
            change (eFiber (v₂ j) ((eFiber (v₂ j)).symm ⟨j, rfl⟩)).1 = j
            rw [Equiv.apply_symm_apply] }
      apply Quotient.sound
      exact ⟨τ⁻¹, funext fun i ↦ (eFiber (v₁ i) ⟨i, rfl⟩).2⟩
    · intro ⟨s, hs⟩
      obtain ⟨l, rfl⟩ := Quotient.exists_rep s
      have hlen : l.length = k := hs
      let v : Fin k → m := fun i ↦ l.get (i.cast hlen.symm)
      refine ⟨Quotient.mk _ v, Subtype.ext ?_⟩
      change (↑(List.ofFn v) : Multiset m) = ↑l
      exact congrArg _ (List.ext_get (by simp [hlen]) fun n h1 h2 ↦ by simp [v])
  rw [horb, Sym.card_sym_eq_multichoose, multichoose_mul_factorial_eq_prod_range]
  push_cast; rfl

/-- **Exact $k$-copy Haar pure-state average** (Eq. 59):
for any pure state density matrix $\rho$ on a nonempty finite index type $m$,
$\mathbb{E}_{U \in \mathrm{U}(m)}[(U \rho U^{\dagger})^{\otimes k}] =
\frac{1}{\prod_{i=0}^{k-1} (|m| + i)} \sum_{\pi \in S_k} T_\pi$. -/
theorem haarTensorTwirl_pureStateMatrix {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (k : ℕ) {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) :
    Matrix.haarTensorTwirl k (ρ.kroneckerPower (Fin k)) =
      (∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i))⁻¹ •
        ∑ π : Equiv.Perm (Fin k), permOp m π := by
  have hprod_ne : (∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      have hm : 0 < Fintype.card m := Fintype.card_pos
      exact_mod_cast (show (Fintype.card m + i : ℕ) ≠ 0 by omega)
  let c : Equiv.Perm (Fin k) → ℂ := fun _ ↦ (∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i))⁻¹
  rw [Finset.smul_sum]
  exact haarTensorTwirl_eq_of_mem_permOp_span_of_trace_eq (ρ.kroneckerPower (Fin k)) c fun σ ↦ by
    rw [← Finset.smul_sum, mul_smul_comm, Matrix.trace_smul, Finset.mul_sum]
    have hshift : ∑ π : Equiv.Perm (Fin k), permOp m σ * permOp m π =
        ∑ π : Equiv.Perm (Fin k), permOp m π := by
      simp_rw [← permOp_mul]; exact Equiv.sum_comp (Equiv.mulLeft σ) (fun π ↦ permOp m π)
    rw [hshift, trace_sum_permOp_eq_prod_range, smul_eq_mul, inv_mul_cancel₀ hprod_ne,
      trace_permOp_mul_pureState_kroneckerPower σ hρ]

/-- Exact Haar integral of $\mathrm{Tr}(O (U \rho U^{\dagger})^{\otimes k})$ for any operator $O$
and pure state $\rho$. -/
theorem haarIntegral_trace_mul_kroneckerPower_pureState {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (k : ℕ) (O : Matrix (Fin k → m) (Fin k → m) ℂ)
    {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) :
    (∫ U : Matrix.unitaryGroup m ℂ,
      (O * (unitaryConj U ρ).kroneckerPower (Fin k)).trace
        ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) =
      (∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i))⁻¹ *
        ∑ π : Equiv.Perm (Fin k), (O * permOp m π).trace := by
  let Lc := traceMulLeftCLM O
  have hfun : (fun U : Matrix.unitaryGroup m ℂ ↦
      (O * (unitaryConj U ρ).kroneckerPower (Fin k)).trace) =
      fun U ↦ Lc (Matrix.piKronecker (fun _ : Fin k ↦ U.1) * ρ.kroneckerPower (Fin k) *
        (Matrix.piKronecker (fun _ : Fin k ↦ U.1))ᴴ) := by
    funext U; change (O * (unitaryConj U ρ).kroneckerPower (Fin k)).trace =
      (O * (Matrix.piKronecker (fun _ : Fin k ↦ U.1) * ρ.kroneckerPower (Fin k) *
        (Matrix.piKronecker (fun _ : Fin k ↦ U.1))ᴴ)).trace
    congr 2; rw [unitaryConj_def, Matrix.kroneckerPower_mul, Matrix.kroneckerPower_mul,
      ← piKronecker_const_eq_kroneckerPower (A := U.1),
      ← piKronecker_const_eq_kroneckerPower (A := U.1ᴴ), ← Matrix.piKronecker_conjTranspose]
  rw [hfun, Lc.integral_comp_comm (Matrix.integrable_unitaryGroup_piKronecker_conj k _),
    ← Matrix.haarTensorTwirl_def, haarTensorTwirl_pureStateMatrix k hρ]
  change (O * ((∏ i ∈ Finset.range k, ((Fintype.card m : ℂ) + i))⁻¹ •
    ∑ π : Equiv.Perm (Fin k), permOp m π)).trace = _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, Matrix.trace_sum]

/-! ### Part 6: Unitary Transitivity on Pure States and Fiducial-State Independence (Eq. 1) -/

/-- Unitary conjugation by the identity unitary leaves every matrix unchanged. -/
@[simp]
theorem unitaryConj_one {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    unitaryConj (1 : Matrix.unitaryGroup m ℂ) X = X := by simp [unitaryConj_def]

/-- Unitary conjugation is a left multiplicative action of $\mathrm{U}(m)$. -/
theorem unitaryConj_mul {m : Type*} [Fintype m] [DecidableEq m]
    (U V : Matrix.unitaryGroup m ℂ) (X : Matrix m m ℂ) :
    unitaryConj (U * V) X = unitaryConj U (unitaryConj V X) := by
  change (U.1 * V.1) * X * (U.1 * V.1)ᴴ = U.1 * (V.1 * X * V.1ᴴ) * U.1ᴴ
  rw [Matrix.conjTranspose_mul]; simp only [mul_assoc]

/-- Every Hermitian idempotent trace-$1$ matrix $\rho$ is the rank-one density matrix
`Matrix.pureStateDensity ψ` of a unit vector $\psi \in \mathrm{EuclideanSpace}\,\mathbb{C}\,m$. -/
theorem IsPureStateMatrix.exists_pureStateDensity {m : Type*} [Fintype m]
    {ρ : Matrix m m ℂ} (hρ : IsPureStateMatrix ρ) :
    ∃ ψ : EuclideanSpace ℂ m, ‖ψ‖ = 1 ∧ ρ = Matrix.pureStateDensity ψ := by
  rcases hρ with ⟨hH, hIdem, hTr⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : m, ρ j₀ j₀ ≠ 0 := by
    by_contra! hall; exact one_ne_zero (hTr.symm.trans (by simp [Matrix.trace, hall]))
  set r : ℝ := ∑ k : m, Complex.normSq (ρ k j₀)
  have hdiag : ρ j₀ j₀ = (r : ℂ) := by
    conv_lhs => rw [← hIdem, Matrix.mul_apply]
    dsimp [r]; push_cast; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hH.apply j₀ k, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  have hr_ne : r ≠ 0 := fun hr0 ↦ hj₀ (by rw [hdiag, hr0, Complex.ofReal_zero])
  have hr_pos : 0 < r := lt_of_le_of_ne
    (Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _) hr_ne.symm
  set s : ℝ := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
  have hs_sq : s ^ 2 = r := Real.sq_sqrt hr_pos.le
  let ψ : EuclideanSpace ℂ m := WithLp.toLp 2 fun x ↦ ((s⁻¹ : ℝ) : ℂ) * ρ x j₀
  have hψ_norm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm (x : m) : ‖ψ.ofLp x‖ ^ 2 = (s ^ 2)⁻¹ * Complex.normSq (ρ x j₀) := by
        change ‖((s⁻¹ : ℝ) : ℂ) * ρ x j₀‖ ^ 2 = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos),
          mul_pow, inv_pow, ← Complex.normSq_eq_norm_sq]
      simp_rw [hterm, ← Finset.mul_sum]; change (s ^ 2)⁻¹ * r = 1; rw [hs_sq, inv_mul_cancel₀ hr_ne]
    nlinarith [norm_nonneg ψ]
  let Q := Matrix.pureStateDensity ψ
  have hQ : IsPureStateMatrix Q := isPureStateMatrix_pureStateDensity hψ_norm
  have hQ_entry (x y : m) : Q x y = ((r⁻¹ : ℝ) : ℂ) * (ρ x j₀ * ρ j₀ y) := by
    change (((s⁻¹ : ℝ) : ℂ) * ρ x j₀) * star (((s⁻¹ : ℝ) : ℂ) * ρ y j₀) = _
    have hsinv : (s⁻¹ : ℝ) * (s⁻¹ : ℝ) = r⁻¹ := by rw [← mul_inv, ← sq, hs_sq]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hH.apply j₀ y,
      ← hsinv, Complex.ofReal_mul]; ring
  have hρQ : ρ * Q = Q := by
    ext x y; rw [Matrix.mul_apply]; simp_rw [hQ_entry]
    have hsum : ∑ k : m, ρ x k * (((r⁻¹ : ℝ) : ℂ) * (ρ k j₀ * ρ j₀ y)) =
        ((r⁻¹ : ℝ) : ℂ) * ((∑ k : m, ρ x k * ρ k j₀) * ρ j₀ y) := by
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, show (∑ k : m, ρ x k * ρ k j₀) = (ρ * ρ) x j₀ from rfl, hIdem, ← hQ_entry]
  have hQρ : Q * ρ = Q := by
    have : Q * ρ = (ρᴴ * Qᴴ)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
    rw [this, hH.eq, hQ.1.eq, hρQ, hQ.1.eq]
  have hdiff_sq : (ρ - Q)ᴴ * (ρ - Q) = ρ - Q := by
    rw [Matrix.conjTranspose_sub, hH.eq, hQ.1.eq]
    calc (ρ - Q) * (ρ - Q) = ρ * ρ - ρ * Q - Q * ρ + Q * Q := by noncomm_ring
      _ = ρ - Q := by rw [hIdem, hρQ, hQρ, hQ.2.1]; abel
  refine ⟨ψ, hψ_norm, sub_eq_zero.mp <| eq_zero_of_trace_conjTranspose_mul_self_re_eq_zero ?_⟩
  rw [hdiff_sq, Matrix.trace_sub, hTr, hQ.2.2, sub_self, Complex.zero_re]

private lemma exists_unitary_compBasisState_eq_pureStateDensity {m : Type*} [Fintype m]
    [DecidableEq m] (i₀ : m) {ψ : EuclideanSpace ℂ m} (hψ : ‖ψ‖ = 1) :
    ∃ U : Matrix.unitaryGroup m ℂ,
      unitaryConj U (compBasisState i₀) = Matrix.pureStateDensity ψ := by
  have hortho : Orthonormal ℂ (({i₀} : Set m).domRestrict (fun _ : m ↦ ψ)) := by
    rw [orthonormal_iff_ite]; intro a b; rcases Subtype.ext (a.2.trans b.2.symm) with rfl
    simp only [↓reduceIte, Set.domRestrict_apply]; rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := m)) hortho
  let e₀ : OrthonormalBasis m ℂ (EuclideanSpace ℂ m) := EuclideanSpace.basisFun m ℂ
  let U : Matrix.unitaryGroup m ℂ :=
    ⟨e₀.toBasis.toMatrix ⇑b, OrthonormalBasis.toMatrix_orthonormalBasis_mem_unitary e₀ b⟩
  have hU_entry (x k : m) : (U : Matrix m m ℂ) x k = (b k).ofLp x := by
    change (e₀.toBasis.toMatrix ⇑b) x k = (b k).ofLp x
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  refine ⟨U, ?_⟩; ext x y
  simp only [unitaryConj_def, Matrix.mul_apply, Matrix.conjTranspose_apply, compBasisState_apply,
    mul_ite, mul_one, mul_zero, ite_and]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul, hU_entry,
    hb i₀ (Set.mem_singleton i₀), Matrix.pureStateDensity_def, Matrix.pureVecDensity_apply]

/-- **Unitary transitivity on pure state density matrices:** for any two pure state density
matrices $\rho_1, \rho_2$ on a finite index type $m$, there exists $V \in \mathrm{U}(m)$ such
that $V \rho_1 V^{\dagger} = \rho_2$. -/
theorem exists_unitary_unitaryConj_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ρ₁ ρ₂ : Matrix m m ℂ} (hρ₁ : IsPureStateMatrix ρ₁) (hρ₂ : IsPureStateMatrix ρ₂) :
    ∃ V : Matrix.unitaryGroup m ℂ, unitaryConj V ρ₁ = ρ₂ := by
  obtain ⟨ψ₁, hψ₁, rfl⟩ := hρ₁.exists_pureStateDensity
  obtain ⟨ψ₂, hψ₂, rfl⟩ := hρ₂.exists_pureStateDensity
  have ⟨i₀⟩ : Nonempty m := by by_contra! h; linarith [Subsingleton.elim ψ₁ 0 ▸ norm_zero]
  obtain ⟨U₁, hU₁⟩ := exists_unitary_compBasisState_eq_pureStateDensity i₀ hψ₁
  obtain ⟨U₂, hU₂⟩ := exists_unitary_compBasisState_eq_pureStateDensity i₀ hψ₂
  exact ⟨U₂ * U₁⁻¹, by rw [← hU₁, ← unitaryConj_mul, mul_assoc, inv_mul_cancel, mul_one, hU₂]⟩

/-- **Fiducial-state independence of the Haar pure-state expectation** (Section 2, Eq. 1):
for any function $f : \mathrm{Mat}_{m \times m}(\mathbb{C}) \to E$ into a
real normed space and any two pure state density matrices $\rho_1, \rho_2$, the Haar integral
$\int_{\mathrm{U}(m)} f(U \rho_0 U^{\dagger})\,\mathrm{d}U$ is independent of the choice of
fiducial pure state $\rho_0$. -/
theorem haarIntegral_pureState_indep {m : Type*} [Fintype m] [DecidableEq m]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix m m ℂ → E) {ρ₁ ρ₂ : Matrix m m ℂ}
    (hρ₁ : IsPureStateMatrix ρ₁) (hρ₂ : IsPureStateMatrix ρ₂) :
    (∫ U : Matrix.unitaryGroup m ℂ, f (unitaryConj U ρ₁)
        ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) =
      ∫ U : Matrix.unitaryGroup m ℂ, f (unitaryConj U ρ₂)
        ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ) := by
  obtain ⟨V, rfl⟩ := exists_unitary_unitaryConj_eq hρ₁ hρ₂
  simp_rw [← unitaryConj_mul]
  exact (Matrix.integral_unitaryGroup_mul_right (fun U ↦ f (unitaryConj U ρ₁)) V).symm

end Papers.arxiv_2501_19261
