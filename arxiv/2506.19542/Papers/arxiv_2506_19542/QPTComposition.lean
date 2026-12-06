module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.QPT
public import CslibFrontier.Probability.IID
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Code
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Composition, Convex Linearity, and Circuit Embedding for QPT Algorithms

This module provides the operational composition calculus for the QPT model of
`Papers.arxiv_2506_19542.QPT`:

## Main definitions

* `productDevice`: embed a `w`-qubit `DeviceState` into an `m`-qubit register at offset `off`
  alongside an untouched `(m - w)`-qubit state `ρ_rest`.
* `mixDevice`: convex mixture of a finite family of `DeviceState`s.

## Main results

* `runWith_shiftProgram_product`: executing a wire-shifted sub-program on a product register acts
  faithfully on the shifted block and leaves complementary wires unchanged.
* `runWith_map_fst_mixDevice`: classical output distributions of quantum programs are affine in
  convex mixtures of initial density matrices.
* `runWith_resetRange_suffix_bind`: resetting suffix wires `[q, m)` equals tracing them out in
  expectation for any downstream classical readout.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Matrix Turing.MultiTapeTM
open scoped Kronecker NNReal ComplexOrder

/-! ### Elementary Positive-Semidefinite Matrix Helpers -/

/-- The real part of the trace of a complex positive-semidefinite matrix is nonnegative. -/
private theorem posSemidef_trace_re_nonneg {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp (hA.diag_nonneg)).1

/-- A complex positive-semidefinite matrix with zero diagonal is identically zero. -/
private theorem posSemidef_eq_zero_of_diag_eq_zero {ι : Type*}
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (hdiag : ∀ i, A i i = 0) (p q : ι) :
    A p q = 0 := by
  classical
  by_cases hpq : p = q
  · subst hpq; exact hdiag p
  · let x : ι →₀ ℂ := Finsupp.single p (-A p q) + Finsupp.single q 1
    have hnonneg := hA.2 x
    have hsum : (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) =
        -((2 : ℂ) * (star (A p q) * A p q)) := by
      have hx_supp : x.support ⊆ {p, q} := by
        intro i hi
        have hne : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply hne
        simp [x, hnot.1, hnot.2]
      have hxp : x p = -A p q := by simp [x, hpq]
      have hxq : x q = 1 := by simp [x, Ne.symm hpq]
      have hterm (i : ι) :
          (x.sum fun j xj => star (x i) * A i j * xj) =
            star (x i) * A i p * (-A p q) + star (x i) * A i q * 1 := by
        rw [Finsupp.sum_of_support_subset _ hx_supp _ (fun _ _ => by simp)]
        rw [Finset.sum_pair hpq, hxp, hxq]
      rw [Finsupp.sum_of_support_subset _ hx_supp _ (fun _ _ => by simp)]
      rw [Finset.sum_pair hpq, hterm p, hterm q, hxp, hxq, hdiag p, hdiag q]
      have hherm : A q p = star (A p q) := by
        have := congrFun (congrFun hA.isHermitian q) p
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hherm]
      simp only [star_neg, star_one, mul_zero, zero_mul, zero_add, add_zero, mul_one, one_mul]
      ring
    rw [hsum] at hnonneg
    have hre := (Complex.nonneg_iff.mp hnonneg).1
    have hre' : -2 * Complex.normSq (A p q) ≥ 0 := by
      have hval : (-((2 : ℂ) * (star (A p q) * A p q))).re = -2 * Complex.normSq (A p q) := by
        simp [Complex.mul_re, Complex.normSq_apply]
      linarith
    have hnsq : Complex.normSq (A p q) = 0 :=
      le_antisymm (by linarith) (Complex.normSq_nonneg _)
    exact Complex.normSq_eq_zero.mp hnsq

/-! ### Empty Oracle Queries Are No-Ops -/

/-- Executing a coherent query against `emptyOracle` leaves every `DeviceState` unchanged. -/
theorem DeviceState.instruction_emptyOracle_query {m : ℕ} (s : DeviceState m Unit Unit) :
    s.instruction emptyOracle .query = s := by
  rw [DeviceState.instruction_apply, OracleGateCode.toPlacedGate?]
  simp only [Nat.add_zero, Nat.zero_le, ↓reduceDIte]
  let A : Fin (0 + 0) ↪ Fin m := Fin.castLEEmb (Nat.zero_le m)
  have hmat : (xorQuery emptyOracle A).matrix = 1 := by
    apply Subtype.ext
    ext y z
    rw [← PlacedGate.eval_ket_apply]
    have hket : (xorQuery emptyOracle A).eval (ket z) = ket z := by
      let qr := queryRegisters A z
      have hz : z = (queryRegisters A).symm (qr.1, qr.2.1, qr.2.2) :=
        ((queryRegisters A).symm_apply_apply z).symm
      conv_lhs => rw [hz]
      rw [xorQuery_eval_ket]
      have hzero : qr.2.1 + emptyOracle qr.1 = qr.2.1 := funext fun i => i.elim0
      rw [hzero, ← hz]
    rw [hket, ket_apply, UnitaryGroup.one_val, Matrix.one_apply]
  rw [hmat, DeviceState.evolve_one]

/-! ### Product Registers and Shifted Sub-Program Semantics -/

/-- Equivalence splitting `Fin m → Bool` into the contiguous block `[off, off + w)` and the
complementary `m - w` wires (`off + w ≤ m`). -/
@[expose] def splitBlock {off w m : ℕ} (h : off + w ≤ m) :
    (Fin m → Bool) ≃ (Fin w → Bool) × (Fin (m - w) → Bool) where
  toFun x :=
    (fun i => x ⟨off + i.val, by omega⟩,
     fun j => x ⟨if j.val < off then j.val else j.val + w, by split_ifs <;> omega⟩)
  invFun p k :=
    if hk1 : k.val < off then p.2 ⟨k.val, by omega⟩
    else if hk2 : k.val < off + w then p.1 ⟨k.val - off, by omega⟩
    else p.2 ⟨k.val - w, by omega⟩
  left_inv x := by
    funext k
    by_cases hk1 : k.val < off
    · simp only [hk1, ↓reduceDIte]
      exact congrArg x (Fin.ext (by simp))
    · by_cases hk2 : k.val < off + w
      · simp only [hk1, hk2, ↓reduceDIte]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · simp only [hk1, hk2, ↓reduceDIte]
        have hnot : ¬ (k.val - w < off) := by omega
        exact congrArg x (Fin.ext (by simp only [hnot, ↓reduceIte]; omega))
  right_inv p := by
    ext i
    · have h1 : ¬ (off + i.val < off) := by omega
      have h2 : off + i.val < off + w := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg p.1 (Fin.ext (Nat.add_sub_cancel_left off i.val))
    · by_cases hi : i.val < off
      · simp only [hi, ↓reduceIte, ↓reduceDIte]
      · have h1 : ¬ (i.val + w < off) := by omega
        have h2 : ¬ (i.val + w < off + w) := by omega
        simp only [hi, ↓reduceIte, h1, h2, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel i.val w))

/-- Forward evaluation of `splitBlock`. -/
theorem splitBlock_apply {off w m : ℕ} (h : off + w ≤ m) (x : Fin m → Bool) :
    splitBlock h x =
      (fun i => x ⟨off + i.val, by omega⟩,
       fun j => x ⟨if j.val < off then j.val else j.val + w, by split_ifs <;> omega⟩) := rfl

/-- First projection of `splitBlock`: wires in `[off, off + w)`. -/
theorem splitBlock_fst {off w m : ℕ} (h : off + w ≤ m) (x : Fin m → Bool) :
    (splitBlock h x).1 = fun i => x ⟨off + i.val, by omega⟩ := rfl

/-- Second projection of `splitBlock`: complementary wires outside `[off, off + w)`. -/
theorem splitBlock_snd {off w m : ℕ} (h : off + w ≤ m) (x : Fin m → Bool) :
    (splitBlock h x).2 =
      fun j => x ⟨if j.val < off then j.val else j.val + w, by split_ifs <;> omega⟩ := rfl

/-- Inverse evaluation of `splitBlock` on wire `k`. -/
theorem splitBlock_symm_apply {off w m : ℕ} (h : off + w ≤ m)
    (p : (Fin w → Bool) × (Fin (m - w) → Bool)) (k : Fin m) :
    (splitBlock h).symm p k =
      if hk1 : k.val < off then p.2 ⟨k.val, by omega⟩
      else if hk2 : k.val < off + w then p.1 ⟨k.val - off, by omega⟩
      else p.2 ⟨k.val - w, by omega⟩ := rfl

/-- Embed a `w`-qubit `DeviceState` on wires `[off, off + w)` alongside an independent
`(m - w)`-qubit state `ρ_rest` on the remaining wires. -/
noncomputable def productDevice {off w m : ℕ} (h : off + w ≤ m)
    (s : DeviceState w Unit Unit) (ρ_rest : QuantumState (m - w)) : DeviceState m Unit Unit where
  density :=
    let e : (Fin m → Bool) × Unit ≃ (Fin w → Bool) × (Fin (m - w) → Bool) :=
      (Equiv.prodPUnit _).trans (splitBlock h)
    Matrix.reindex e.symm e.symm ((deviceToQuantumState s).density ⊗ₖ ρ_rest.density)
  isDensityMatrix := by
    let e : (Fin m → Bool) × Unit ≃ (Fin w → Bool) × (Fin (m - w) → Bool) :=
      (Equiv.prodPUnit _).trans (splitBlock h)
    refine ⟨?_, ?_⟩
    · have hkr : ((deviceToQuantumState s).density ⊗ₖ ρ_rest.density).PosSemidef :=
        (deviceToQuantumState s).isDensityMatrix.posSemidef.kronecker
          ρ_rest.isDensityMatrix.posSemidef
      simpa only [Matrix.reindex_apply, Equiv.symm_symm] using hkr.submatrix e
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      rw [Equiv.sum_comp e (fun a => ((deviceToQuantumState s).density ⊗ₖ ρ_rest.density) a a)]
      change ((deviceToQuantumState s).density ⊗ₖ ρ_rest.density).trace = 1
      rw [Matrix.trace_kronecker, (deviceToQuantumState s).isDensityMatrix.trace_eq_one,
        ρ_rest.isDensityMatrix.trace_eq_one, mul_one]
  serviceState := ()

/-- Entry formula for `productDevice`. -/
theorem productDevice_density {off w m : ℕ} (h : off + w ≤ m)
    (s : DeviceState w Unit Unit) (ρ_rest : QuantumState (m - w))
    (p q : (Fin m → Bool) × Unit) :
    (productDevice h s ρ_rest).density p q =
      s.density ((splitBlock h p.1).1, ()) ((splitBlock h q.1).1, ()) *
        ρ_rest.density (splitBlock h p.1).2 (splitBlock h q.1).2 := by
  simp [productDevice, Matrix.reindex_apply, deviceToQuantumState_density]

/-- At offset `0`, `productDevice` with `zero (m - w)` agrees with `QuantumState.toDevice`. -/
theorem productDevice_zero_offset {w m : ℕ} (h : w ≤ m) (ρ : QuantumState w) :
    productDevice (off := 0) (by simpa using h) (ρ.toDevice le_rfl) (QuantumState.zero (m - w)) =
      ρ.toDevice h := by
  apply DeviceState.ext
  · ext p q
    rw [productDevice_density, QuantumState.toDevice_density, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.embedPrefix_density]
    have hsplit_eq : ∀ z : Fin m → Bool,
        splitBlock (off := 0) (by simpa using h) z = QuantumState.splitPrefix h z := by
      intro z
      ext i
      · simp [splitBlock, QuantumState.splitPrefix_apply]; rfl
      · simp [splitBlock, QuantumState.splitPrefix_apply, Nat.add_comm]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, hsplit_eq]
    have hsub (z : Fin m → Bool) :
        (QuantumState.splitPrefix (le_rfl : w ≤ w) (QuantumState.splitPrefix h z).1).1 =
          (QuantumState.splitPrefix h z).1 := rfl
    have hz0 : (QuantumState.zero (w - w)).density
        (QuantumState.splitPrefix (le_rfl : w ≤ w) (QuantumState.splitPrefix h p.1).1).2
        (QuantumState.splitPrefix (le_rfl : w ≤ w) (QuantumState.splitPrefix h q.1).1).2 = 1 := by
      rw [QuantumState.zero_density, pureState_apply, ket_apply, ket_apply]
      have h1 : (QuantumState.splitPrefix (le_rfl : w ≤ w) (QuantumState.splitPrefix h p.1).1).2 =
          fun _ => false := funext fun i => Fin.elim0 (Nat.sub_self w ▸ i)
      have h2 : (QuantumState.splitPrefix (le_rfl : w ≤ w) (QuantumState.splitPrefix h q.1).1).2 =
          fun _ => false := funext fun i => Fin.elim0 (Nat.sub_self w ▸ i)
      simp [h1, h2]
    rw [hsub p.1, hsub q.1, hz0, mul_one]
  · rfl

/-- On all-zero registers, `productDevice` produces `zeroDevice m`. -/
theorem productDevice_zero {off w m : ℕ} (h : off + w ≤ m) :
    productDevice h (zeroDevice w) (QuantumState.zero (m - w)) = zeroDevice m := by
  apply DeviceState.ext
  · ext p q
    rw [productDevice_density, zeroDevice_density, zeroDevice_density,
      QuantumState.zero_density, QuantumState.zero_density, QuantumState.zero_density,
      pureState_apply, pureState_apply, pureState_apply, ket_apply, ket_apply, ket_apply,
      ket_apply, ket_apply, ket_apply]
    have hiff (x : Fin m → Bool) :
        ((splitBlock h x).1 = fun _ => false) ∧ ((splitBlock h x).2 = fun _ => false) ↔
          x = fun _ => false := by
      constructor
      · rintro ⟨h1, h2⟩
        have heq : splitBlock h x = splitBlock h (fun _ => false) := by
          ext i
          · exact (congrFun h1 i).trans rfl
          · exact (congrFun h2 i).trans rfl
        exact (splitBlock h).injective heq
      · intro hx; subst hx; exact ⟨rfl, rfl⟩
    by_cases hp : p.1 = fun _ => false <;> by_cases hq : q.1 = fun _ => false
    · have hp' := (hiff p.1).mpr hp
      have hq' := (hiff q.1).mpr hq
      rw [hp'.1, hp'.2, hq'.1, hq'.2, hp, hq]
      simp
    · have hq' := mt (hiff q.1).mp hq
      by_cases hq1 : (splitBlock h q.1).1 = fun _ => false
      · have hq2 : (splitBlock h q.1).2 ≠ fun _ => false := fun h2 => hq' ⟨hq1, h2⟩
        simp [hq, hq2]
      · simp [hq, hq1]
    · have hp' := mt (hiff p.1).mp hp
      by_cases hp1 : (splitBlock h p.1).1 = fun _ => false
      · have hp2 : (splitBlock h p.1).2 ≠ fun _ => false := fun h2 => hp' ⟨hp1, h2⟩
        simp [hp, hp2]
      · simp [hp, hp1]
    · have hp' := mt (hiff p.1).mp hp
      by_cases hp1 : (splitBlock h p.1).1 = fun _ => false
      · have hp2 : (splitBlock h p.1).2 ≠ fun _ => false := fun h2 => hp' ⟨hp1, h2⟩
        simp [hp, hp2]
      · simp [hp, hp1]
  · rfl

/-- Applying a shifted gate to `productDevice` acts only on the inner `w`-qubit state. -/
private theorem evolve_mapWires_productDevice {off w m : ℕ} (h : off + w ≤ m)
    (g : PlacedGate w) (s : DeviceState w Unit Unit) (ρ_rest : QuantumState (m - w)) :
    (productDevice h s ρ_rest).evolve
        (g.mapWires (blockEmb off (by omega : off + w ≤ m))).matrix =
      productDevice h (s.evolve g.matrix) ρ_rest := by
  let e : Fin w ↪ Fin m := blockEmb off (by omega)
  have he_comp (x : Fin m → Bool) : x ∘ e = (splitBlock h x).1 := by
    funext i
    simp [e, blockEmb, splitBlock, Nat.add_comm]
  have hagree_iff (y x : Fin m → Bool) :
      AgreeOff e y x ↔ (splitBlock h y).2 = (splitBlock h x).2 := by
    constructor
    · intro hag
      funext j
      apply hag ⟨if j.val < off then j.val else j.val + w, by split_ifs <;> omega⟩
      intro i heq
      have hval := congrArg Fin.val heq
      simp only [e, blockEmb_apply_val] at hval
      split_ifs at hval <;> omega
    · intro h2 k hk
      by_cases hk1 : k.val < off
      · have := congrFun h2 ⟨k.val, by omega⟩
        simpa [splitBlock, hk1] using this
      · by_cases hk2 : k.val < off + w
        · have hne := hk ⟨k.val - off, by omega⟩
          apply absurd _ hne
          exact Fin.ext (by simp only [e, blockEmb_apply_val]; omega)
        · have := congrFun h2 ⟨k.val - w, by omega⟩
          have hnot : ¬ (k.val - w < off) := by omega
          simpa [splitBlock, hnot, show k.val - w + w = k.val by omega] using this
  apply DeviceState.ext
  · ext p q
    rw [DeviceState.evolve_density, densityConj_apply, productDevice_density,
      DeviceState.evolve_density, densityConj_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, PlacedGate.matrix_mapWires, productDevice_density]
    let M : (Fin w → Bool) → (Fin w → Bool) → ℂ := fun u v => (g.matrix : Matrix _ _ ℂ) u v
    have hgate_rw (y x : Fin m → Bool) :
        (if AgreeOff (blockEmb off (by omega : off + w ≤ m)) y x then
          (g.matrix : Matrix _ _ ℂ) (y ∘ blockEmb off (by omega : off + w ≤ m))
            (x ∘ blockEmb off (by omega : off + w ≤ m)) else 0) =
        if (splitBlock h y).2 = (splitBlock h x).2 then
          M (splitBlock h y).1 (splitBlock h x).1 else 0 := by
      rw [if_congr (hagree_iff y x) (by rw [he_comp, he_comp]) rfl]
    simp only [hgate_rw]
    have hsum_left (b : (Fin m → Bool) × Unit) :
        (∑ a : (Fin m → Bool) × Unit,
          (if (splitBlock h p.1).2 = (splitBlock h a.1).2 then
            M (splitBlock h p.1).1 (splitBlock h a.1).1 else 0) *
          (s.density ((splitBlock h a.1).1, ()) ((splitBlock h b.1).1, ()) *
            ρ_rest.density (splitBlock h a.1).2 (splitBlock h b.1).2)) =
        (∑ u : (Fin w → Bool) × Unit,
          M (splitBlock h p.1).1 u.1 *
            s.density u ((splitBlock h b.1).1, ())) *
          ρ_rest.density (splitBlock h p.1).2 (splitBlock h b.1).2 := by
      let ev : (Fin m → Bool) × Unit ≃ ((Fin w → Bool) × (Fin (m - w) → Bool)) :=
        (Equiv.prodPUnit _).trans (splitBlock h)
      rw [← Equiv.sum_comp ev.symm]
      simp only [ev, Equiv.symm_trans_apply, Equiv.prodPUnit_symm_apply, Equiv.apply_symm_apply]
      rw [Fintype.sum_prod_type_right]
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_eq_single (splitBlock h p.1).2]
      · simp only [↓reduceIte, ← mul_assoc, ← Finset.sum_mul]
        congr 1
        rw [Fintype.sum_prod_type_right]
        simp
      · intro r _ hr
        simp [Ne.symm hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hlhs :
        (∑ b : (Fin m → Bool) × Unit,
          (∑ a : (Fin m → Bool) × Unit,
            (if (splitBlock h p.1).2 = (splitBlock h a.1).2 then
              M (splitBlock h p.1).1 (splitBlock h a.1).1 else 0) *
              (if True then (1 : ℂ) else 0) *
              (s.density ((splitBlock h a.1).1, ()) ((splitBlock h b.1).1, ()) *
                ρ_rest.density (splitBlock h a.1).2 (splitBlock h b.1).2)) *
          star ((if (splitBlock h q.1).2 = (splitBlock h b.1).2 then
            M (splitBlock h q.1).1 (splitBlock h b.1).1 else 0) *
            (if True then (1 : ℂ) else 0))) =
        (∑ u : (Fin w → Bool) × Unit,
          (∑ a : (Fin w → Bool) × Unit,
            M (splitBlock h p.1).1 a.1 * s.density a u) *
          star (M (splitBlock h q.1).1 u.1)) *
          ρ_rest.density (splitBlock h p.1).2 (splitBlock h q.1).2 := by
      trans (∑ b : (Fin m → Bool) × Unit,
          ((∑ a : (Fin w → Bool) × Unit,
            M (splitBlock h p.1).1 a.1 * s.density a ((splitBlock h b.1).1, ())) *
            ρ_rest.density (splitBlock h p.1).2 (splitBlock h b.1).2) *
          star (if (splitBlock h q.1).2 = (splitBlock h b.1).2 then
            M (splitBlock h q.1).1 (splitBlock h b.1).1 else 0))
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [ite_true, mul_one, ← hsum_left b]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_one]
      · let ev : (Fin m → Bool) × Unit ≃ ((Fin w → Bool) × (Fin (m - w) → Bool)) :=
          (Equiv.prodPUnit _).trans (splitBlock h)
        rw [← Equiv.sum_comp ev.symm]
        simp only [ev, Equiv.symm_trans_apply, Equiv.prodPUnit_symm_apply, Equiv.apply_symm_apply]
        rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_eq_single (splitBlock h q.1).2]
        · simp only [↓reduceIte, mul_right_comm _ (ρ_rest.density _ _), ← Finset.sum_mul]
          congr 1
          rw [Fintype.sum_prod_type_right]
          simp only [Fintype.sum_unique]
        · intro r _ hr
          simp [Ne.symm hr]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hlhs]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ite_true, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_one]
  · rfl

/-- Measuring shifted wire `i + off` on `productDevice` matches measuring wire `i` on `s`. -/
private theorem measure_shift_productDevice {off w m : ℕ} (h : off + w ≤ m)
    (i : Fin w) (s : DeviceState w Unit Unit) (ρ_rest : QuantumState (m - w)) :
    (productDevice h s ρ_rest).measure (fun x => x ⟨off + i.val, by omega⟩) =
      (s.measure (fun x => x i)).map (fun p => (p.1, productDevice h p.2 ρ_rest)) := by
  let readM : (Fin m → Bool) → Bool := fun x => x ⟨off + i.val, by omega⟩
  let readW : (Fin w → Bool) → Bool := fun x => x i
  have hread (x : Fin m → Bool) : readM x = readW (splitBlock h x).1 := rfl
  let ev : (Fin m → Bool) × Unit ≃ (Fin w → Bool) × (Fin (m - w) → Bool) :=
    (Equiv.prodPUnit _).trans (splitBlock h)
  have hbranch (y : Bool) (p q : (Fin m → Bool) × Unit) :
      classicalDensityBranch (readM ∘ Prod.fst) y (productDevice h s ρ_rest).density p q =
        classicalDensityBranch (readW ∘ Prod.fst) y s.density
          ((splitBlock h p.1).1, ()) ((splitBlock h q.1).1, ()) *
          ρ_rest.density (splitBlock h p.1).2 (splitBlock h q.1).2 := by
    simp only [classicalDensityBranch_apply, Function.comp_apply, hread, productDevice_density]
    split_ifs <;> simp
  have htrace (y : Bool) :
      (classicalDensityBranch (readM ∘ Prod.fst) y (productDevice h s ρ_rest).density).trace =
        (classicalDensityBranch (readW ∘ Prod.fst) y s.density).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, hbranch]
    rw [← Equiv.sum_comp ev.symm]
    simp only [ev, Equiv.symm_trans_apply, Equiv.prodPUnit_symm_apply, Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    have htr_rest : ∑ r : Fin (m - w) → Bool, ρ_rest.density r r = 1 :=
      ρ_rest.isDensityMatrix.trace_eq_one
    rw [← Finset.sum_mul, htr_rest, mul_one]
    rw [Fintype.sum_prod_type_right]
    simp
  have hlaw :
      (POVM.basis.measureDensity (productDevice h s ρ_rest).density
        (productDevice h s ρ_rest).isDensityMatrix).map (readM ∘ Prod.fst) =
      (POVM.basis.measureDensity s.density s.isDensityMatrix).map (readW ∘ Prod.fst) := by
    ext y
    rw [map_measureDensity_basis_apply, map_measureDensity_basis_apply, htrace]
  rw [← PMF.bind_pure ((productDevice h s ρ_rest).measure readM), ← PMF.bind_pure_comp]
  change ((productDevice h s ρ_rest).measure readM).bind (fun p => PMF.pure (p.1, p.2)) =
    (s.measure readW).bind (fun p => PMF.pure (p.1, productDevice h p.2 ρ_rest))
  rw [DeviceState.measure_bind readM (productDevice h s ρ_rest) (fun y st => PMF.pure (y, st)),
    DeviceState.measure_bind readW s (fun y st => PMF.pure (y, productDevice h st ρ_rest))]
  ext ⟨b, t⟩
  rw [PMF.bindOnSupport_apply, PMF.bindOnSupport_apply]
  refine tsum_congr fun y => ?_
  have hlaw_y :
      (POVM.basis.measureDensity (productDevice h s ρ_rest).density
        (productDevice h s ρ_rest).isDensityMatrix).map (readM ∘ Prod.fst) y =
      (POVM.basis.measureDensity s.density s.isDensityMatrix).map (readW ∘ Prod.fst) y :=
    congrArg (fun p => p y) hlaw
  by_cases hy :
      (POVM.basis.measureDensity s.density s.isDensityMatrix).map (readW ∘ Prod.fst) y = 0
  · have hyM0 :
        (POVM.basis.measureDensity (productDevice h s ρ_rest).density
          (productDevice h s ρ_rest).isDensityMatrix).map (readM ∘ Prod.fst) y = 0 :=
      hlaw_y.trans hy
    rw [dite_eq_left hyM0, dite_eq_left hy, mul_zero, mul_zero]
  · have hyM0 :
        (POVM.basis.measureDensity (productDevice h s ρ_rest).density
          (productDevice h s ρ_rest).isDensityMatrix).map (readM ∘ Prod.fst) y ≠ 0 := by
      rwa [hlaw_y]
    rw [dite_eq_right hyM0, dite_eq_right hy, hlaw_y]
    congr 1
    simp only [PMF.pure_apply]
    have hyW : y ∈ ((POVM.basis.measureDensity s.density s.isDensityMatrix).map
        (readW ∘ Prod.fst)).support := (PMF.mem_support_iff _ y).mpr hy
    have hyM : y ∈ ((POVM.basis.measureDensity (productDevice h s ρ_rest).density
        (productDevice h s ρ_rest).isDensityMatrix).map (readM ∘ Prod.fst)).support :=
      hlaw.symm ▸ hyW
    have hst : (⟨normalizeDensity (classicalDensityBranch (readM ∘ Prod.fst) y
          (productDevice h s ρ_rest).density),
        isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hyM,
        (productDevice h s ρ_rest).serviceState⟩ :
          DeviceState m Unit Unit) =
        productDevice h ⟨normalizeDensity (classicalDensityBranch (readW ∘ Prod.fst) y s.density),
          isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hyW, s.serviceState⟩ ρ_rest := by
      apply DeviceState.ext
      · ext p q
        rw [productDevice_density]
        dsimp only
        rw [normalizeDensity_apply, normalizeDensity_apply]
        simp only [Matrix.smul_apply, hbranch, htrace, Complex.real_smul]
        ring
      · exact Subsingleton.elim _ _
    rw [hst]

/-- Executing a shifted program `shiftProgram off w prog` on a product register
`productDevice h s ρ_rest` acts faithfully on `s` and leaves `ρ_rest` untouched. -/
theorem runWith_shiftProgram_product {β : Type} {off w m : ℕ} (h : off + w ≤ m)
    (prog : WordOracleComp DeviceOp β) (s : DeviceState w Unit Unit)
    (ρ_rest : QuantumState (m - w)) :
    ProbOracleComp.runWith (qHandler m) (shiftProgram off w prog)
      (productDevice h s ρ_rest) =
    (ProbOracleComp.runWith (qHandler w) prog s).map
      (fun p => (p.1, productDevice h p.2 ρ_rest)) := by
  rw [shiftProgram_eq, ProbOracleComp.runWith_interpret_sumHandler]
  symm
  refine ProbOracleComp.runWith_map_state (qHandler w)
    (fun req st => ProbOracleComp.runWith (qHandler m) (shiftHandler off w req) st)
    (fun st => productDevice h st ρ_rest) ?_ prog s
  rintro ⟨op | e, word⟩ st
  · cases op with
    | gate =>
      rw [shiftHandler_gate]
      dsimp only
      by_cases hvalid : encPhaseGateCode (decPhaseGateCode.decode word) == word &&
          decide ((decPhaseGateCode.decode word).WellFormed w)
      · rw [ite_eq_left hvalid]
        have hcond := Bool.and_eq_true_iff.mp hvalid
        have hcode : encPhaseGateCode (decPhaseGateCode.decode word) = word :=
          beq_iff_eq.mp hcond.1
        have hwf : (decPhaseGateCode.decode word).WellFormed w := of_decide_eq_true hcond.2
        set c := decPhaseGateCode.decode word
        have hreqW : (qHandler w) (.inl .gate, word) st =
            PMF.pure ([], st.instruction emptyOracle (.gate c)) := by
          rw [← hcode, qHandler_eq]
          have hs := congrFun (deviceWordHandler_encode (m := w) (κ := Unit) emptyOracle
            emptyService (DeviceRequest.gate (Operation := Empty) c)) st
          simpa only [DeviceRequest.encode, deviceHandler_gate] using hs
        have hreqM : ProbOracleComp.runWith (qHandler m)
            (List.take 0 <$> ProbOracleComp.query
              (spec := fun _ : DeviceOp × List Bool => List Bool)
              (.inl .gate, encPhaseGateCode (shiftPhaseGateCode off c)))
            (productDevice h st ρ_rest) =
            PMF.pure ([], (productDevice h st ρ_rest).instruction emptyOracle
              (.gate (shiftPhaseGateCode off c))) := by
          rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, qHandler_eq]
          have hstep := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
            emptyService (DeviceRequest.gate (Operation := Empty) (shiftPhaseGateCode off c)))
            (productDevice h st ρ_rest)
          simp only [DeviceRequest.encode, deviceHandler_gate] at hstep
          rw [hstep, PMF.pure_map]
          rfl
        rw [hreqW, hreqM, PMF.pure_map]
        congr 1
        refine Prod.ext rfl ?_
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp
          ((PhaseGateCode.isSome_toPlacedGate?_iff (m := w)).mpr hwf)
        have hrel := PhaseGateCode.toPlacedGate?_relabel
          (blockEmb off (by omega : off + w ≤ m)) (· + off)
          (fun i => by simp [blockEmb, Nat.add_comm]) hwf
        rw [hg, Option.map_some] at hrel
        rw [DeviceState.instruction_apply, DeviceState.instruction_apply]
        simp only [OracleGateCode.toPlacedGate?, hg, shiftPhaseGateCode_eq, hrel]
        exact (evolve_mapWires_productDevice h g st ρ_rest).symm
      · rw [ite_eq_right hvalid, ProbOracleComp.runWith_pure]
        have hnoop : (qHandler w) (.inl .gate, word) st = PMF.pure ([], st) := by
          by_cases hex : ∃ c : PhaseGateCode, encPhaseGateCode c = word
          · obtain ⟨c, rfl⟩ := hex
            have hdec : decPhaseGateCode.decode (encPhaseGateCode c) = c :=
              decPhaseGateCode.decode_enc c
            have hnotwf : ¬ c.WellFormed w := by
              intro hwf
              apply hvalid
              rw [hdec]
              simp [hwf]
            rw [qHandler_eq]
            have hstep := congrFun (deviceWordHandler_encode (m := w) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.gate (Operation := Empty) c)) st
            simp only [DeviceRequest.encode, deviceHandler_gate] at hstep
            rw [hstep, DeviceState.instruction_of_invalid]
            simp only [OracleGateCode.toPlacedGate?]
            cases hpg : c.toPlacedGate? w with
            | none => rfl
            | some g =>
              exact absurd ((PhaseGateCode.isSome_toPlacedGate?_iff (m := w)).mp (by simp [hpg]))
                hnotwf
          · rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec w Empty).decodeQuery (.inl .gate, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec w Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate c => exact hex ⟨c, congrArg Prod.snd heq⟩
              | query => simp [DeviceRequest.encode] at heq
              | measure _ => simp [DeviceRequest.encode] at heq
              | service e _ => exact e.elim
        rw [hnoop, PMF.pure_map]
    | query =>
      rw [shiftHandler_query, ProbOracleComp.runWith_pure]
      have hnoop : (qHandler w) (.inl .query, word) st = PMF.pure ([], st) := by
        by_cases hw : word = []
        · subst hw
          rw [qHandler_eq]
          have hstep := congrFun (deviceWordHandler_encode (m := w) (κ := Unit) emptyOracle
            emptyService (DeviceRequest.query (m := w) (Operation := Empty))) st
          simp only [DeviceRequest.encode, deviceHandler_query,
            DeviceState.instruction_emptyOracle_query] at hstep
          exact hstep
        · rw [qHandler_eq]
          apply deviceWordHandler_of_invalid
          cases hq : (DeviceRequest.codec w Empty).decodeQuery (.inl .query, word) with
          | none => rfl
          | some req =>
            exfalso
            have heq := ((DeviceRequest.codec w Empty).decodeQuery_eq_some_iff _ _).mp hq
            rw [DeviceRequest.codec_encodeQuery] at heq
            cases req with
            | gate _ => simp [DeviceRequest.encode] at heq
            | query => exact hw (congrArg Prod.snd heq).symm
            | measure _ => simp [DeviceRequest.encode] at heq
            | service e _ => exact e.elim
      rw [hnoop, PMF.pure_map]
    | measure =>
      rw [shiftHandler_measure]
      dsimp only
      by_cases hvalid : encUnary (Decoder.unary.decode word) == word &&
          decide (Decoder.unary.decode word < w)
      · rw [ite_eq_left hvalid]
        have hcond := Bool.and_eq_true_iff.mp hvalid
        have hword : encUnary (Decoder.unary.decode word) = word := beq_iff_eq.mp hcond.1
        have hlt : Decoder.unary.decode word < w := of_decide_eq_true hcond.2
        set idx := Decoder.unary.decode word
        have hreqW : (qHandler w) (.inl .measure, word) st =
            (st.measure (fun x => x ⟨idx, hlt⟩)).map (fun p => ([p.1], p.2)) := by
          rw [← hword, qHandler_eq]
          have hs := congrFun (deviceWordHandler_encode (m := w) (κ := Unit) emptyOracle
            emptyService (DeviceRequest.measure (Operation := Empty) ⟨idx, hlt⟩)) st
          simpa only [DeviceRequest.encode, deviceHandler_measure] using hs
        have hltM : idx + off < m := by omega
        have hreqM : ProbOracleComp.runWith (qHandler m)
            (List.take 1 <$> ProbOracleComp.query
              (spec := fun _ : DeviceOp × List Bool => List Bool)
              (.inl .measure, encUnary (idx + off)))
            (productDevice h st ρ_rest) =
            ((productDevice h st ρ_rest).measure (fun x => x ⟨off + idx, by omega⟩)).map
              (fun p => ([p.1], p.2)) := by
          rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, qHandler_eq]
          have hstep := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
            emptyService (DeviceRequest.measure (Operation := Empty) ⟨idx + off, hltM⟩))
            (productDevice h st ρ_rest)
          simp only [DeviceRequest.encode, deviceHandler_measure] at hstep
          rw [hstep, PMF.map_comp]
          have hfin : (⟨idx + off, hltM⟩ : Fin m) = ⟨off + idx, by omega⟩ :=
            Fin.ext (Nat.add_comm idx off)
          rw [hfin]
          rfl
        rw [hreqW, hreqM, measure_shift_productDevice h ⟨idx, hlt⟩ st ρ_rest,
          PMF.map_comp, PMF.map_comp]
        rfl
      · rw [ite_eq_right hvalid, ProbOracleComp.runWith_pure]
        have hnoop : (qHandler w) (.inl .measure, word) st = PMF.pure ([], st) := by
          rw [qHandler_eq]
          apply deviceWordHandler_of_invalid
          cases hq : (DeviceRequest.codec w Empty).decodeQuery (.inl .measure, word) with
          | none => rfl
          | some req =>
            exfalso
            have heq := ((DeviceRequest.codec w Empty).decodeQuery_eq_some_iff _ _).mp hq
            rw [DeviceRequest.codec_encodeQuery] at heq
            cases req with
            | gate _ => simp [DeviceRequest.encode] at heq
            | query => simp [DeviceRequest.encode] at heq
            | measure wire =>
              have hw : encUnary wire.val = word := congrArg Prod.snd heq
              apply hvalid
              rw [← hw, Decoder.unary.decode_enc]
              simp [wire.isLt]
            | service e _ => exact e.elim
        rw [hnoop, PMF.pure_map]
  · exact e.elim

/-- Running a wire-shifted program on `zeroDevice m` yields the exact same classical output
distribution as running the original program on `zeroDevice w`. -/
theorem runWith_shiftProgram_zeroDevice {β : Type} {off w m : ℕ} (h : off + w ≤ m)
    (prog : WordOracleComp DeviceOp β) :
    (ProbOracleComp.runWith (qHandler m) (shiftProgram off w prog) (zeroDevice m)).map Prod.fst =
      (ProbOracleComp.runWith (qHandler w) prog (zeroDevice w)).map Prod.fst := by
  rw [← productDevice_zero h, runWith_shiftProgram_product h prog (zeroDevice w), PMF.map_comp]
  rfl

/-! ### Convex Linearity of Quantum Execution -/

/-- Convex mixture of a finite family of `m`-qubit `DeviceState`s. -/
noncomputable def mixDevice {ι : Type*} [Fintype ι] {m : ℕ}
    (μ : PMF ι) (s : ι → DeviceState m Unit Unit) : DeviceState m Unit Unit :=
  (QuantumState.mixFintype μ (fun i => deviceToQuantumState (s i))).toDevice le_rfl

/-- Density-matrix entry formula for `mixDevice`. -/
theorem mixDevice_density {ι : Type*} [Fintype ι] {m : ℕ}
    (μ : PMF ι) (s : ι → DeviceState m Unit Unit) (p q : (Fin m → Bool) × Unit) :
    (mixDevice μ s).density p q = ∑ i : ι, ((μ i).toReal : ℂ) * (s i).density p q := by
  rw [mixDevice, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
    QuantumState.mixFintype_density]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply]
  have hz0 : (QuantumState.zero (m - m)).density
      (QuantumState.splitPrefix (le_rfl : m ≤ m) p.1).2
      (QuantumState.splitPrefix (le_rfl : m ≤ m) q.1).2 = 1 := by
    rw [QuantumState.zero_density, pureState_apply, ket_apply, ket_apply]
    have h1 : (QuantumState.splitPrefix (le_rfl : m ≤ m) p.1).2 = fun _ => false :=
      funext fun i => Fin.elim0 (Nat.sub_self m ▸ i)
    have h2 : (QuantumState.splitPrefix (le_rfl : m ≤ m) q.1).2 = fun _ => false :=
      funext fun i => Fin.elim0 (Nat.sub_self m ▸ i)
    simp [h1, h2]
  rw [hz0, mul_one]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, deviceToQuantumState_density]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : ((QuantumState.splitPrefix (le_rfl : m ≤ m) p.1).1, ()) = p :=
    Prod.ext (funext fun k => rfl) (Subsingleton.elim _ _)
  have hq : ((QuantumState.splitPrefix (le_rfl : m ≤ m) q.1).1, ()) = q :=
    Prod.ext (funext fun k => rfl) (Subsingleton.elim _ _)
  rw [hp, hq]

/-- Unitary evolution commutes with `mixDevice`. -/
private theorem evolve_mixDevice {ι : Type*} [Fintype ι] {m : ℕ}
    (U : unitaryGroup (Fin m → Bool) ℂ) (μ : PMF ι) (s : ι → DeviceState m Unit Unit) :
    (mixDevice μ s).evolve U = mixDevice μ (fun i => (s i).evolve U) := by
  apply DeviceState.ext
  · ext p q
    rw [DeviceState.evolve_density, densityConj_apply, mixDevice_density]
    simp only [Matrix.mul_apply, mixDevice_density, DeviceState.evolve_density, densityConj_apply]
    calc (∑ x : (Fin m → Bool) × Unit,
            (∑ a : (Fin m → Bool) × Unit,
              ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) p a *
                ∑ i : ι, ((μ i).toReal : ℂ) * (s i).density a x) *
            (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) x q)
        = ∑ x, ∑ a, ∑ i,
            ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) p a *
              (((μ i).toReal : ℂ) * (s i).density a x) *
              (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) x q := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ x, ∑ i, ∑ a,
            ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) p a *
              (((μ i).toReal : ℂ) * (s i).density a x) *
              (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) x q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i, ∑ x, ∑ a,
            ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) p a *
              (((μ i).toReal : ℂ) * (s i).density a x) *
              (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) x q :=
          Finset.sum_comm
      _ = ∑ i : ι, ((μ i).toReal : ℂ) *
            ∑ x : (Fin m → Bool) × Unit,
              (∑ a : (Fin m → Bool) × Unit,
                ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) p a * (s i).density a x) *
              (((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) x q := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
  · rfl

/-- Instruction execution commutes with `mixDevice`. -/
private theorem instruction_mixDevice {ι : Type*} [Fintype ι] {m : ℕ}
    (code : OracleGateCode) (μ : PMF ι) (s : ι → DeviceState m Unit Unit) :
    (mixDevice μ s).instruction emptyOracle code =
      mixDevice μ (fun i => (s i).instruction emptyOracle code) := by
  simp only [DeviceState.instruction_apply]
  cases code.toPlacedGate? m emptyOracle with
  | none => rfl
  | some g => exact evolve_mixDevice g.matrix μ s

/-- Classical output distributions of any quantum program are affine in convex mixtures of initial
`DeviceState`s. -/
theorem runWith_map_fst_mixDevice {β ι : Type} [Fintype ι] {m : ℕ}
    (prog : WordOracleComp DeviceOp β) (μ : PMF ι) (s : ι → DeviceState m Unit Unit) :
    (ProbOracleComp.runWith (qHandler m) prog (mixDevice μ s)).map Prod.fst =
      μ.bind fun i => (ProbOracleComp.runWith (qHandler m) prog (s i)).map Prod.fst := by
  induction prog using ProbOracleComp.induction generalizing μ s with
  | pure a =>
    simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.map_bind,
      PMF.bind_map]
    rw [PMF.bind_comm]
    congr 1; funext k
    exact ih k μ s
  | query_bind req cont ih =>
    rcases req with ⟨op | e, word⟩
    · cases op with
      | gate =>
        by_cases hex : ∃ c : PhaseGateCode, encPhaseGateCode c = word
        · obtain ⟨c, rfl⟩ := hex
          have hstep (st : DeviceState m Unit Unit) :
              (qHandler m) (.inl .gate, encPhaseGateCode c) st =
                PMF.pure ([], st.instruction emptyOracle (.gate c)) := by
            rw [qHandler_eq]
            have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.gate (Operation := Empty) c)) st
            simpa only [DeviceRequest.encode, deviceHandler_gate] using hs
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
            PMF.pure_bind, instruction_mixDevice]
          exact ih [] μ (fun i => (s i).instruction emptyOracle (.gate c))
        · have hstep (st : DeviceState m Unit Unit) :
              (qHandler m) (.inl .gate, word) st = PMF.pure ([], st) := by
            rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec m Empty).decodeQuery (.inl .gate, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate c => exact hex ⟨c, congrArg Prod.snd heq⟩
              | query => simp [DeviceRequest.encode] at heq
              | measure _ => simp [DeviceRequest.encode] at heq
              | service e _ => exact e.elim
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
            PMF.pure_bind]
          exact ih [] μ s
      | query =>
        have hstep (st : DeviceState m Unit Unit) :
            (qHandler m) (.inl .query, word) st = PMF.pure ([], st) := by
          by_cases hw : word = []
          · subst hw
            rw [qHandler_eq]
            have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.query (m := m) (Operation := Empty))) st
            simp only [DeviceRequest.encode, deviceHandler_query,
              DeviceState.instruction_emptyOracle_query] at hs
            exact hs
          · rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec m Empty).decodeQuery (.inl .query, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate _ => simp [DeviceRequest.encode] at heq
              | query => exact hw (congrArg Prod.snd heq).symm
              | measure _ => simp [DeviceRequest.encode] at heq
              | service e _ => exact e.elim
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
          PMF.pure_bind]
        exact ih [] μ s
      | measure =>
        by_cases hex : ∃ wire : Fin m, encUnary wire.val = word
        · obtain ⟨wire, rfl⟩ := hex
          have hstep (st : DeviceState m Unit Unit) :
              (qHandler m) (.inl .measure, encUnary wire.val) st =
                (st.measure (fun x => x wire)).map (fun p => ([p.1], p.2)) := by
            rw [qHandler_eq]
            have hs := congrFun (deviceWordHandler_encode (m := m) (κ := Unit) emptyOracle
              emptyService (DeviceRequest.measure (Operation := Empty) wire)) st
            simpa only [DeviceRequest.encode, deviceHandler_measure] using hs
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
            PMF.map_bind, PMF.bind_map, Function.comp_def]
          let read : (Fin m → Bool) → Bool := fun x => x wire
          let pMix := (POVM.basis.measureDensity (mixDevice μ s).density
            (mixDevice μ s).isDensityMatrix).map (read ∘ Prod.fst)
          let pS (i : ι) := (POVM.basis.measureDensity (s i).density
            (s i).isDensityMatrix).map (read ∘ Prod.fst)
          have hbranch_mix (y : Bool) (p q : (Fin m → Bool) × Unit) :
              classicalDensityBranch (read ∘ Prod.fst) y (mixDevice μ s).density p q =
                ∑ i : ι, ((μ i).toReal : ℂ) *
                  classicalDensityBranch (read ∘ Prod.fst) y (s i).density p q := by
            simp only [classicalDensityBranch_apply, mixDevice_density]
            split_ifs <;> simp
          have htr_mix (y : Bool) :
              (classicalDensityBranch (read ∘ Prod.fst) y (mixDevice μ s).density).trace.re =
                ∑ i : ι, (μ i).toReal *
                  (classicalDensityBranch (read ∘ Prod.fst) y (s i).density).trace.re := by
            simp only [Matrix.trace, Matrix.diag_apply, hbranch_mix, Complex.re_sum,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
          have hpMix_eq (y : Bool) : pMix y = ∑ i : ι, μ i * pS i y := by
            simp only [pMix, pS, map_measureDensity_basis_apply, htr_mix]
            rw [ENNReal.ofReal_sum_of_nonneg]
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal (μ.apply_ne_top i)]
            · intro i _
              exact mul_nonneg ENNReal.toReal_nonneg
                (posSemidef_trace_re_nonneg
                  (classicalDensityBranch_posSemidef _ _ (s i).isDensityMatrix.posSemidef))
          rw [DeviceState.measure_bind read (mixDevice μ s)
            (fun y st => (ProbOracleComp.runWith (qHandler m) (cont [y]) st).map Prod.fst)]
          have hrhs : (μ.bind fun i => ((s i).measure read).bind fun x =>
              (ProbOracleComp.runWith (qHandler m) (cont [x.1]) x.2).map Prod.fst) =
              μ.bind fun i => (pS i).bindOnSupport fun y hy =>
                (ProbOracleComp.runWith (qHandler m) (cont [y])
                  ⟨normalizeDensity (classicalDensityBranch (read ∘ Prod.fst) y (s i).density),
                    isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hy, ()⟩).map
                    Prod.fst := by
            congr 1; funext i
            exact DeviceState.measure_bind read (s i)
              (fun y st => (ProbOracleComp.runWith (qHandler m) (cont [y]) st).map Prod.fst)
          rw [hrhs]
          ext b
          rw [PMF.bindOnSupport_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
          simp_rw [PMF.bindOnSupport_apply, tsum_fintype, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy0 : pMix y = 0
          · have hy : y ∉ pMix.support := (PMF.apply_eq_zero_iff pMix y).mp hy0
            change pMix y * (if h : pMix y = 0 then 0 else _) = _
            rw [dite_eq_left hy0, mul_zero]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [hpMix_eq y] at hy0
            have hprod0 : μ i * pS i y = 0 :=
              (Finset.sum_eq_zero_iff.mp hy0) i (Finset.mem_univ i)
            rcases mul_eq_zero.mp hprod0 with hμ0 | hps0
            · simp [hμ0]
            · simp [hps0]
          · have hy : y ∈ pMix.support := (PMF.mem_support_iff pMix y).mpr hy0
            change pMix y * (if h : pMix y = 0 then 0 else _) = _
            rw [dite_eq_right hy0]
            let ν : PMF ι := PMF.ofFintype (fun i => μ i * pS i y / pMix y) (by
              simp_rw [ENNReal.div_eq_inv_mul]
              rw [← Finset.mul_sum, ← hpMix_eq y, ← ENNReal.div_eq_inv_mul]
              exact ENNReal.div_self hy0 (pMix.apply_ne_top y))
            classical
            let sPost (i : ι) : DeviceState m Unit Unit :=
              if hiy : y ∈ (pS i).support then
                ⟨normalizeDensity (classicalDensityBranch (read ∘ Prod.fst) y (s i).density),
                  isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hiy, ()⟩
              else s i
            have hmix_post :
                (⟨normalizeDensity (classicalDensityBranch (read ∘ Prod.fst) y
                    (mixDevice μ s).density),
                  isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hy, ()⟩ :
                    DeviceState m Unit Unit) = mixDevice ν sPost := by
              apply DeviceState.ext
              · ext p q
                dsimp only
                rw [mixDevice_density, normalizeDensity_apply, Matrix.smul_apply,
                  hbranch_mix, Complex.real_smul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hνi : (ν i).toReal = (μ i).toReal * (pS i y).toReal / (pMix y).toReal := by
                  simp [ν, ENNReal.toReal_div, ENNReal.toReal_mul]
                have htr_pMix : (classicalDensityBranch (read ∘ Prod.fst) y
                    (mixDevice μ s).density).trace.re = (pMix y).toReal := by
                  have htr_nn : 0 ≤ (classicalDensityBranch (read ∘ Prod.fst) y
                      (mixDevice μ s).density).trace.re :=
                    posSemidef_trace_re_nonneg (classicalDensityBranch_posSemidef _ _
                      (mixDevice μ s).isDensityMatrix.posSemidef)
                  have hpm : pMix y = ENNReal.ofReal (classicalDensityBranch (read ∘ Prod.fst) y
                      (mixDevice μ s).density).trace.re := map_measureDensity_basis_apply _ _ _ _
                  rw [hpm, ENNReal.toReal_ofReal htr_nn]
                by_cases hiy : y ∈ (pS i).support
                · have htr_si : (classicalDensityBranch (read ∘ Prod.fst) y
                      (s i).density).trace.re = (pS i y).toReal := by
                    have hnn : 0 ≤ (classicalDensityBranch (read ∘ Prod.fst) y
                        (s i).density).trace.re :=
                      posSemidef_trace_re_nonneg (classicalDensityBranch_posSemidef _ _
                        (s i).isDensityMatrix.posSemidef)
                    have hps : pS i y = ENNReal.ofReal (classicalDensityBranch (read ∘ Prod.fst) y
                        (s i).density).trace.re := map_measureDensity_basis_apply _ _ _ _
                    rw [hps, ENNReal.toReal_ofReal hnn]
                  have hsi_pos : (pS i y).toReal ≠ 0 :=
                    ne_of_gt (ENNReal.toReal_pos ((PMF.mem_support_iff (pS i) y).mp hiy)
                      ((pS i).apply_ne_top y))
                  simp only [sPost, hiy, ↓reduceDIte, normalizeDensity_apply, Matrix.smul_apply,
                    Complex.real_smul, hνi, htr_pMix, htr_si]
                  have hsi_ne : ((pS i y).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi_pos
                  push_cast
                  field_simp [hsi_ne]
                · have hps0 : pS i y = 0 := (PMF.apply_eq_zero_iff (pS i) y).mpr hiy
                  have htr0 : (classicalDensityBranch (read ∘ Prod.fst) y
                      (s i).density).trace.re = 0 := by
                    have hnn : 0 ≤ (classicalDensityBranch (read ∘ Prod.fst) y
                        (s i).density).trace.re :=
                      posSemidef_trace_re_nonneg (classicalDensityBranch_posSemidef _ _
                        (s i).isDensityMatrix.posSemidef)
                    have hps : pS i y = ENNReal.ofReal (classicalDensityBranch (read ∘ Prod.fst) y
                        (s i).density).trace.re := map_measureDensity_basis_apply _ _ _ _
                    rw [hps0] at hps
                    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hps.symm) hnn
                  have hbr0 : classicalDensityBranch (read ∘ Prod.fst) y (s i).density p q = 0 := by
                    have hpsd := classicalDensityBranch_posSemidef (read ∘ Prod.fst) y
                      (s i).isDensityMatrix.posSemidef
                    refine posSemidef_eq_zero_of_diag_eq_zero hpsd (fun a => ?_) p q
                    have hre0 : ((classicalDensityBranch (read ∘ Prod.fst) y
                        (s i).density) a a).re = 0 := by
                      have hsum : ∑ x, ((classicalDensityBranch (read ∘ Prod.fst) y
                          (s i).density) x x).re = 0 := by
                        simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr0
                      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
                        (Complex.nonneg_iff.mp (hpsd.diag_nonneg)).1)).mp hsum a (Finset.mem_univ a)
                    exact Complex.ext hre0 (Complex.nonneg_iff.mp (hpsd.diag_nonneg)).2.symm
                  simp [hνi, hps0, hbr0]
              · rfl
            rw [hmix_post, ih [y] ν sPost, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiy0 : pS i y = 0
            · rw [dite_eq_left hiy0]
              simp [ν, hiy0]
            · have hiy : y ∈ (pS i).support := (PMF.mem_support_iff (pS i) y).mpr hiy0
              rw [dite_eq_right hiy0]
              simp only [ν, PMF.ofFintype_apply, sPost, hiy, ↓reduceDIte]
              rw [← mul_assoc, ENNReal.mul_div_cancel hy0 (pMix.apply_ne_top y), mul_assoc]
        · have hstep (st : DeviceState m Unit Unit) :
              (qHandler m) (.inl .measure, word) st = PMF.pure ([], st) := by
            rw [qHandler_eq]
            apply deviceWordHandler_of_invalid
            cases hq : (DeviceRequest.codec m Empty).decodeQuery (.inl .measure, word) with
            | none => rfl
            | some req =>
              exfalso
              have heq := ((DeviceRequest.codec m Empty).decodeQuery_eq_some_iff _ _).mp hq
              rw [DeviceRequest.codec_encodeQuery] at heq
              cases req with
              | gate _ => simp [DeviceRequest.encode] at heq
              | query => simp [DeviceRequest.encode] at heq
              | measure wire => exact hex ⟨wire, congrArg Prod.snd heq⟩
              | service e _ => exact e.elim
          simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hstep,
            PMF.pure_bind]
          exact ih [] μ s
    · exact e.elim

/-- `QuantumInputQPT.eval` is affine in finite convex mixtures `QuantumState.mixFintype`. -/
theorem QuantumInputQPT.eval_mixFintype {ι : Type} [Fintype ι]
    (Q : QuantumInputQPT) (x : List Bool) {q : ℕ} (μ : PMF ι) (f : ι → QuantumState q) :
    Q.eval x (QuantumState.mixFintype μ f) = μ.bind fun i => Q.eval x (f i) := by
  have hdev : (QuantumState.mixFintype μ f).toDevice (Q.inWidth_le x.length q) =
      mixDevice μ (fun i => (f i).toDevice (Q.inWidth_le x.length q)) := by
    apply DeviceState.ext
    · ext p r
      rw [mixDevice_density, QuantumState.toDevice_density, QuantumState.embedPrefix_density,
        QuantumState.mixFintype_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, QuantumState.toDevice_density, QuantumState.embedPrefix_density, mul_assoc]
    · rfl
  simp only [QuantumInputQPT.eval_eq, hdev]
  exact runWith_map_fst_mixDevice (Q.program (x, q)) μ
    (fun i => (f i).toDevice (Q.inWidth_le x.length q))

/-! ### Resetting Suffix Wires Implements Partial Trace in Expectation -/

/-- The mixed `DeviceState` obtained by measuring wire `w` and resetting it to `|0⟩`. -/
private noncomputable def resetWireMix {m : ℕ} (w : Fin m) (s : DeviceState m Unit Unit) :
    DeviceState m Unit Unit := by
  classical
  let μ := (POVM.basis.measureDensity s.density s.isDensityMatrix).map
    ((fun x : Fin m → Bool => x w) ∘ Prod.fst)
  exact mixDevice μ fun y =>
    if hy : y ∈ μ.support then
      let sm : DeviceState m Unit Unit :=
        ⟨normalizeDensity (classicalDensityBranch ((fun x : Fin m → Bool => x w) ∘ Prod.fst)
          y s.density), isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hy, ()⟩
      if y then sm.instruction emptyOracle (.gate (false, false, w.val, [])) else sm
    else s

/-- Density-matrix entry formula for `resetWireMix`: partial trace over wire `w` tensored with
`|0⟩⟨0|` on wire `w`. -/
private theorem resetWireMix_density {m : ℕ} (w : Fin m) (s : DeviceState m Unit Unit)
    (p q : (Fin m → Bool) × Unit) :
    (resetWireMix w s).density p q =
      if p.1 w = false ∧ q.1 w = false then
        ∑ b : Bool, s.density (Function.update p.1 w b, ()) (Function.update q.1 w b, ())
      else 0 := by
  classical
  let read : (Fin m → Bool) → Bool := fun x => x w
  let μ := (POVM.basis.measureDensity s.density s.isDensityMatrix).map (read ∘ Prod.fst)
  change (mixDevice μ _).density p q = _
  rw [mixDevice_density, Fintype.sum_bool, Fintype.sum_bool]
  have hterm (b : Bool) :
      ((μ b).toReal : ℂ) *
        (if hy : b ∈ μ.support then
          let sm : DeviceState m Unit Unit :=
            ⟨normalizeDensity (classicalDensityBranch (read ∘ Prod.fst) b s.density),
              isDensityMatrix_normalize_classicalDensityBranch _ _ _ _ hy, ()⟩
          if b then sm.instruction emptyOracle (.gate (false, false, w.val, [])) else sm
        else s).density p q =
      if p.1 w = false ∧ q.1 w = false then
        s.density (Function.update p.1 w b, ()) (Function.update q.1 w b, ())
      else 0 := by
    by_cases hy : b ∈ μ.support
    · have htr_eq : (classicalDensityBranch (read ∘ Prod.fst) b s.density).trace.re =
          (μ b).toReal := by
        have hnn : 0 ≤ (classicalDensityBranch (read ∘ Prod.fst) b s.density).trace.re :=
          posSemidef_trace_re_nonneg
            (classicalDensityBranch_posSemidef _ _ s.isDensityMatrix.posSemidef)
        have hμ : μ b = ENNReal.ofReal
            (classicalDensityBranch (read ∘ Prod.fst) b s.density).trace.re :=
          map_measureDensity_basis_apply _ _ _ _
        rw [hμ, ENNReal.toReal_ofReal hnn]
      have hpos : ((μ b).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (ENNReal.toReal_pos
          ((PMF.mem_support_iff μ b).mp hy) (μ.apply_ne_top b)))
      simp only [hy, ↓reduceDIte]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, normalizeDensity_apply, Matrix.smul_apply,
          Complex.real_smul, htr_eq, classicalDensityBranch_apply, Function.comp_apply, read]
        by_cases hpf : p.1 w = false ∧ q.1 w = false
        · have hpupd : Function.update p.1 w false = p.1 := by
            funext k; by_cases hk : k = w <;> simp [Function.update, hk, hpf.1]
          have hqupd : Function.update q.1 w false = q.1 := by
            funext k; by_cases hk : k = w <;> simp [Function.update, hk, hpf.2]
          simp only [hpf, and_self, ↓reduceIte, hpupd, hqupd]
          have hp2 : p = (p.1, ()) := Prod.ext rfl (Subsingleton.elim _ _)
          have hq2 : q = (q.1, ()) := Prod.ext rfl (Subsingleton.elim _ _)
          rw [← hp2, ← hq2]
          push_cast
          field_simp [hpos]
        · simp [hpf]
      · simp only [↓reduceIte, density_instruction_not, normalizeDensity_apply, Matrix.smul_apply,
          Complex.real_smul, htr_eq, classicalDensityBranch_apply, Function.comp_apply, read,
          Function.update_self]
        by_cases hpf : p.1 w = false ∧ q.1 w = false
        · simp only [hpf, Bool.not_false, and_self, ↓reduceIte]
          have hp2 : (Function.update p.1 w true, p.2) = (Function.update p.1 w true, ()) :=
            Prod.ext rfl (Subsingleton.elim _ _)
          have hq2 : (Function.update q.1 w true, q.2) = (Function.update q.1 w true, ()) :=
            Prod.ext rfl (Subsingleton.elim _ _)
          rw [hp2, hq2]
          push_cast
          field_simp [hpos]
        · simp [hpf]
    · have hμ0 : μ b = 0 := (PMF.apply_eq_zero_iff μ b).mpr hy
      have htr0 : (classicalDensityBranch (read ∘ Prod.fst) b s.density).trace.re = 0 := by
        have hnn : 0 ≤ (classicalDensityBranch (read ∘ Prod.fst) b s.density).trace.re :=
          posSemidef_trace_re_nonneg
            (classicalDensityBranch_posSemidef _ _ s.isDensityMatrix.posSemidef)
        have hμ : μ b = ENNReal.ofReal
            (classicalDensityBranch (read ∘ Prod.fst) b s.density).trace.re :=
          map_measureDensity_basis_apply _ _ _ _
        rw [hμ0] at hμ
        exact le_antisymm (ENNReal.ofReal_eq_zero.mp hμ.symm) hnn
      have hbr0 (a c : (Fin m → Bool) × Unit) :
          classicalDensityBranch (read ∘ Prod.fst) b s.density a c = 0 := by
        have hpsd := classicalDensityBranch_posSemidef (read ∘ Prod.fst) b
          s.isDensityMatrix.posSemidef
        refine posSemidef_eq_zero_of_diag_eq_zero hpsd (fun x => ?_) a c
        have hre0 : ((classicalDensityBranch (read ∘ Prod.fst) b s.density) x x).re = 0 := by
          have hsum : ∑ z, ((classicalDensityBranch (read ∘ Prod.fst) b s.density) z z).re = 0 := by
            simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr0
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun z _ =>
            (Complex.nonneg_iff.mp hpsd.diag_nonneg).1)).mp hsum x (Finset.mem_univ x)
        exact Complex.ext hre0 (Complex.nonneg_iff.mp hpsd.diag_nonneg).2.symm
      simp only [hμ0, ENNReal.toReal_zero, Complex.ofReal_zero, zero_mul]
      split_ifs with hpf
      · have := hbr0 (Function.update p.1 w b, ()) (Function.update q.1 w b, ())
        simpa [classicalDensityBranch_apply, read] using this.symm
      · rfl
  rw [hterm true, hterm false]
  split_ifs <;> simp

/-- Running `resetWire w.val` followed by any program `cont` yields the same classical output
distribution as running `cont` on `resetWireMix w s`. -/
private theorem runWith_resetWire_bind_map_fst {β : Type} {m : ℕ} (w : Fin m)
    (cont : WordOracleComp DeviceOp β) (s : DeviceState m Unit Unit) :
    (ProbOracleComp.runWith (qHandler m) (resetWire w.val >>= fun _ => cont) s).map Prod.fst =
      (ProbOracleComp.runWith (qHandler m) cont (resetWireMix w s)).map Prod.fst := by
  classical
  let read : (Fin m → Bool) → Bool := fun x => x w
  let μ := (POVM.basis.measureDensity s.density s.isDensityMatrix).map (read ∘ Prod.fst)
  rw [resetWire_eq, bind_assoc, ProbOracleComp.runWith_bind, qHandler_eq,
    DeviceProgram.runWith_measure emptyOracle emptyService w s, PMF.map_bind]
  rw [DeviceState.measure_bind read s
    (fun y sm => (ProbOracleComp.runWith (deviceWordHandler emptyOracle emptyService)
      ((if y = true then DeviceProgram.gate (false, false, w.val, []) else pure ()) >>=
        fun _ => cont) sm).map Prod.fst)]
  rw [← qHandler_eq, resetWireMix, runWith_map_fst_mixDevice]
  ext b
  rw [PMF.bindOnSupport_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  by_cases hy0 : μ y = 0
  · change μ y * (if h : μ y = 0 then 0 else _) = _
    rw [dite_eq_left hy0, hy0, zero_mul, zero_mul]
  · have hy : y ∈ μ.support := (PMF.mem_support_iff μ y).mpr hy0
    change μ y * (if h : μ y = 0 then 0 else _) = _
    rw [dite_eq_right hy0]
    congr 1
    have hy' : y ∈ ((POVM.basis.measureDensity s.density s.isDensityMatrix).map
        ((fun x : Fin m → Bool => x w) ∘ Prod.fst)).support := hy
    rw [dite_eq_left hy']
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      congr 2
    · simp only [↓reduceIte, ProbOracleComp.runWith_bind]
      rw [qHandler_eq, DeviceProgram.runWith_gate emptyOracle emptyService, PMF.pure_bind,
        ← qHandler_eq]

/-- Helper: overwrite wires `[q, q + k)` of basis string `x` with `z : Fin k → Bool`. -/
private def overwriteRange {q k m : ℕ} (x : Fin m → Bool) (z : Fin k → Bool) : Fin m → Bool :=
  fun i => if hi : q ≤ i.val ∧ i.val < q + k then z ⟨i.val - q, by omega⟩ else x i

/-- Iterated `resetWireMix` over wires `q, q + 1, …, q + k - 1`. -/
private noncomputable def resetRangeMix {m : ℕ} (q : ℕ) :
    ℕ → DeviceState m Unit Unit → DeviceState m Unit Unit
  | 0, s => s
  | k + 1, s =>
    if hk : q + k < m then resetWireMix ⟨q + k, hk⟩ (resetRangeMix q k s)
    else resetRangeMix q k s

/-- Density-matrix entry formula for `resetRangeMix`. -/
private theorem resetRangeMix_density {q m : ℕ} :
    ∀ k (_hk : q + k ≤ m) (s : DeviceState m Unit Unit) (p r : (Fin m → Bool) × Unit),
      (resetRangeMix q k s).density p r =
        if ∀ j : Fin m, q ≤ j.val → j.val < q + k → p.1 j = false ∧ r.1 j = false then
          ∑ z : Fin k → Bool,
            s.density (overwriteRange (q := q) p.1 z, ()) (overwriteRange (q := q) r.1 z, ())
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro _ s p r
    simp only [resetRangeMix, Nat.add_zero]
    have hvac : ∀ j : Fin m, q ≤ j.val → j.val < q → p.1 j = false ∧ r.1 j = false :=
      fun j h1 h2 => absurd h2 (by omega)
    rw [ite_eq_left hvac, Fintype.sum_subsingleton _ Fin.elim0]
    have hp : (overwriteRange (q := q) p.1 Fin.elim0, ()) = p := by
      refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
      simp [overwriteRange]
    have hr : (overwriteRange (q := q) r.1 Fin.elim0, ()) = r := by
      refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
      simp [overwriteRange]
    rw [hp, hr]
  | succ k ih =>
    intro hk s p r
    have hlt : q + k < m := by omega
    simp only [resetRangeMix, hlt, ↓reduceDIte, resetWireMix_density]
    have hcond_iff :
        (p.1 ⟨q + k, hlt⟩ = false ∧ r.1 ⟨q + k, hlt⟩ = false) ∧
          (∀ j : Fin m, q ≤ j.val → j.val < q + k → p.1 j = false ∧ r.1 j = false) ↔
        (∀ j : Fin m, q ≤ j.val → j.val < q + (k + 1) → p.1 j = false ∧ r.1 j = false) := by
      constructor
      · rintro ⟨hlast, hprev⟩ j hj1 hj2
        by_cases hjk : j.val = q + k
        · exact (Fin.ext hjk : j = ⟨q + k, hlt⟩) ▸ hlast
        · exact hprev j hj1 (by omega)
      · intro hall
        exact ⟨hall ⟨q + k, hlt⟩ (by dsimp; omega) (by dsimp; omega),
          fun j h1 h2 => hall j h1 (by omega)⟩
    by_cases hlast : p.1 ⟨q + k, hlt⟩ = false ∧ r.1 ⟨q + k, hlt⟩ = false
    · rw [ite_eq_left hlast]
      by_cases hprev : ∀ j : Fin m, q ≤ j.val → j.val < q + k → p.1 j = false ∧ r.1 j = false
      · rw [ite_eq_left (hcond_iff.mp ⟨hlast, hprev⟩)]
        have hstep_eq (b : Bool) :
            (resetRangeMix q k s).density
              (Function.update p.1 ⟨q + k, hlt⟩ b, ())
              (Function.update r.1 ⟨q + k, hlt⟩ b, ()) =
            ∑ z : Fin k → Bool,
              s.density (overwriteRange (q := q) p.1 (Fin.snoc (α := fun _ => Bool) z b), ())
                (overwriteRange (q := q) r.1 (Fin.snoc (α := fun _ => Bool) z b), ()) := by
          rw [ih (by omega) s]
          have hprev' : ∀ j : Fin m, q ≤ j.val → j.val < q + k →
              Function.update p.1 ⟨q + k, hlt⟩ b j = false ∧
                Function.update r.1 ⟨q + k, hlt⟩ b j = false := by
            intro j hj1 hj2
            have hne : j ≠ ⟨q + k, hlt⟩ := fun he => by
              have := congrArg Fin.val he; dsimp at this; omega
            simpa [Function.update, hne] using hprev j hj1 hj2
          rw [ite_eq_left hprev']
          refine Finset.sum_congr rfl fun z _ => ?_
          have hupd (x : Fin m → Bool) :
              overwriteRange (q := q) (Function.update x ⟨q + k, hlt⟩ b) z =
                overwriteRange (q := q) x (Fin.snoc (α := fun _ => Bool) z b) := by
            funext i
            simp only [overwriteRange]
            by_cases hi1 : q ≤ i.val ∧ i.val < q + k
            · have hi2 : q ≤ i.val ∧ i.val < q + (k + 1) := ⟨hi1.1, by omega⟩
              rw [dite_eq_left hi1, dite_eq_left hi2]
              have hlt' : i.val - q < k := by omega
              change z ⟨i.val - q, hlt'⟩ =
                Fin.snoc (α := fun _ => Bool) z b (Fin.castSucc ⟨i.val - q, hlt'⟩)
              rw [Fin.snoc_castSucc]
            · by_cases hi2 : q ≤ i.val ∧ i.val < q + (k + 1)
              · rw [dite_eq_right hi1, dite_eq_left hi2]
                have heq : i = ⟨q + k, hlt⟩ := Fin.ext (by dsimp; omega)
                have hlast' : (⟨i.val - q, by omega⟩ : Fin (k + 1)) = Fin.last k :=
                  Fin.ext (by dsimp [Fin.last]; omega)
                rw [hlast', Fin.snoc_last, heq, Function.update_self]
              · rw [dite_eq_right hi1, dite_eq_right hi2]
                have hne : i ≠ ⟨q + k, hlt⟩ := fun he => hi2 ⟨by simp [he], by simp [he]⟩
                simp [Function.update, hne]
          rw [hupd p.1, hupd r.1]
        simp_rw [hstep_eq]
        let esnoc : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun zb => Fin.snoc (α := fun _ => Bool) zb.1 zb.2
            invFun := fun z => (Fin.init z, z (Fin.last k))
            left_inv := fun ⟨z, b⟩ => by ext <;> simp [Fin.init_snoc, Fin.snoc_last]
            right_inv := fun z => Fin.snoc_init_self z }
        rw [← Equiv.sum_comp esnoc, Fintype.sum_prod_type_right]
        rfl
      · rw [ite_eq_right (mt hcond_iff.mpr (fun hc => hprev hc.2))]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ih (by omega) s, ite_eq_right]
        intro hc
        apply hprev
        intro j hj1 hj2
        have hne : j ≠ ⟨q + k, hlt⟩ := fun he => by
          have := congrArg Fin.val he; dsimp at this; omega
        simpa [Function.update, hne] using hc j hj1 hj2
    · rw [ite_eq_right hlast, ite_eq_right (mt hcond_iff.mpr (fun hc => hlast hc.1))]

/-- Resetting the full suffix `[q, m)` equals tracing out wires `[q, m)` and embedding on
`|0^(m - q)⟩`. -/
private theorem resetRangeMix_suffix_eq {q m : ℕ} (h : q ≤ m) (s : DeviceState m Unit Unit) :
    resetRangeMix q (m - q) s = ((deviceToQuantumState s).traceSuffix h).toDevice h := by
  apply DeviceState.ext
  · ext p r
    rw [resetRangeMix_density (m - q) (by omega) s p r, QuantumState.toDevice_density,
      QuantumState.embedPrefix_density, QuantumState.traceSuffix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, partialTraceRight_apply, QuantumState.zero_density,
      pureState_apply, ket_apply, deviceToQuantumState_density]
    have hsuf_iff (x : Fin m → Bool) :
        (QuantumState.splitPrefix h x).2 = (fun _ => false) ↔
          ∀ j : Fin m, q ≤ j.val → j.val < q + (m - q) → x j = false := by
      constructor
      · intro h2 j hj1 _
        have := congrFun h2 ⟨j.val - q, by omega⟩
        simpa [QuantumState.splitPrefix_apply, show q + (j.val - q) = j.val by omega] using this
      · intro hall
        funext i
        exact hall ⟨q + i.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hboth_iff :
        ((QuantumState.splitPrefix h p.1).2 = (fun _ => false) ∧
          (QuantumState.splitPrefix h r.1).2 = (fun _ => false)) ↔
        (∀ j : Fin m, q ≤ j.val → j.val < q + (m - q) → p.1 j = false ∧ r.1 j = false) := by
      rw [hsuf_iff p.1, hsuf_iff r.1]
      constructor
      · rintro ⟨hp, hr⟩ j h1 h2; exact ⟨hp j h1 h2, hr j h1 h2⟩
      · intro hall; exact ⟨fun j h1 h2 => (hall j h1 h2).1, fun j h1 h2 => (hall j h1 h2).2⟩
    by_cases hcond :
        ∀ j : Fin m, q ≤ j.val → j.val < q + (m - q) → p.1 j = false ∧ r.1 j = false
    · have h2 := hboth_iff.mpr hcond
      rw [ite_eq_left hcond]
      simp only [h2.1, h2.2, ↓reduceIte, star_one, mul_one]
      refine Finset.sum_congr rfl fun z _ => ?_
      have harg (x : Fin m → Bool) :
          (QuantumState.splitPrefix h).symm ((QuantumState.splitPrefix h x).1, z) =
            overwriteRange (q := q) x z := by
        funext i
        simp only [QuantumState.splitPrefix_symm_apply, QuantumState.splitPrefix_apply,
          overwriteRange]
        by_cases hi : i.val < q
        · have hnot : ¬ (q ≤ i.val ∧ i.val < q + (m - q)) := by omega
          simp [hi, hnot]
        · have hyes : q ≤ i.val ∧ i.val < q + (m - q) := by omega
          simp [hi, hyes]
      rw [harg p.1, harg r.1]
    · rw [ite_eq_right hcond]
      have hnot : ¬ ((QuantumState.splitPrefix h p.1).2 = (fun _ => false) ∧
          (QuantumState.splitPrefix h r.1).2 = (fun _ => false)) :=
        mt hboth_iff.mp hcond
      by_cases hp : (QuantumState.splitPrefix h p.1).2 = fun _ => false
      · have hr : (QuantumState.splitPrefix h r.1).2 ≠ fun _ => false := fun h2 => hnot ⟨hp, h2⟩
        simp [hr]
      · simp [hp]
  · rfl

/-- Resetting the suffix wires `[q, m)` via `resetRange q (m - q)` followed by any program `cont`
has the exact same classical output distribution as running `cont` on
`((deviceToQuantumState s).traceSuffix h).toDevice h`. -/
theorem runWith_resetRange_suffix_bind {β : Type} {q m : ℕ} (h : q ≤ m)
    (cont : WordOracleComp DeviceOp β) (s : DeviceState m Unit Unit) :
    (ProbOracleComp.runWith (qHandler m) (resetRange q (m - q) >>= fun _ => cont) s).map Prod.fst =
      (ProbOracleComp.runWith (qHandler m) cont
        (((deviceToQuantumState s).traceSuffix h).toDevice h)).map Prod.fst := by
  have hcnt : ∀ n (st₀ : DeviceState m Unit Unit) (r : ℕ) (st₁ : DeviceState m Unit Unit),
      (r, st₁) ∈ (ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate n (fun idx => (fun _ => idx + 1) <$> resetWire (q + idx)) 0)
        st₀).support → r = n := by
    intro n
    induction n with
    | zero =>
      intro _ _ _ hmem
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
      exact hmem.1
    | succ n ihn =>
      intro st₀ r st₁ hmem
      rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨r₀, sm⟩, hsm, hst⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      have hr0 := ihn st₀ r₀ sm hsm
      rw [hr0, ProbOracleComp.runWith_map] at hst
      obtain ⟨⟨_, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hst
      exact (Prod.mk.inj heq).1.symm
  have hstep : ∀ k (hk : q + k ≤ m) (kcont : WordOracleComp DeviceOp β)
      (st : DeviceState m Unit Unit),
      (ProbOracleComp.runWith (qHandler m)
        (OracleComp.iterate k (fun idx => (fun _ => idx + 1) <$> resetWire (q + idx)) 0 >>=
          fun _ => kcont) st).map Prod.fst =
      (ProbOracleComp.runWith (qHandler m) kcont (resetRangeMix q k st)).map Prod.fst := by
    intro k
    induction k with
    | zero =>
      intro _ kcont st
      simp [OracleComp.iterate_zero, resetRangeMix]
    | succ k ih =>
      intro hk kcont st
      rw [OracleComp.iterate_succ, bind_assoc, ProbOracleComp.runWith_bind, PMF.map_bind]
      have hinner (idx : ℕ) (st' : DeviceState m Unit Unit) :
          (ProbOracleComp.runWith (qHandler m)
            (((fun _ => idx + 1) <$> resetWire (q + idx)) >>= fun _ => kcont) st').map Prod.fst =
          (ProbOracleComp.runWith (qHandler m) (resetWire (q + idx) >>= fun _ => kcont)
            st').map Prod.fst := by
        rw [bind_map_left]
      have hcongr :
          ((ProbOracleComp.runWith (qHandler m)
            (OracleComp.iterate k (fun idx => (fun _ => idx + 1) <$> resetWire (q + idx)) 0)
            st).bind fun x =>
              (ProbOracleComp.runWith (qHandler m)
                (((fun _ => x.1 + 1) <$> resetWire (q + x.1)) >>= fun _ => kcont) x.2).map
                Prod.fst) =
          (ProbOracleComp.runWith (qHandler m)
            (OracleComp.iterate k (fun idx => (fun _ => idx + 1) <$> resetWire (q + idx)) 0 >>=
              fun _ => (resetWire (q + k) >>= fun _ => kcont)) st).map Prod.fst := by
        rw [ProbOracleComp.runWith_bind, PMF.map_bind]
        ext b
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_congr fun x => ?_
        by_cases hx : x ∈ (ProbOracleComp.runWith (qHandler m)
            (OracleComp.iterate k (fun idx => (fun _ => idx + 1) <$> resetWire (q + idx)) 0)
            st).support
        · rw [hcnt k st x.1 x.2 hx, hinner]
        · simp [(PMF.apply_eq_zero_iff _ x).mpr hx]
      rw [hcongr, ih (by omega) (resetWire (q + k) >>= fun _ => kcont) st]
      have hlt : q + k < m := by omega
      rw [resetRangeMix, dite_eq_left hlt]
      exact runWith_resetWire_bind_map_fst ⟨q + k, hlt⟩ kcont (resetRangeMix q k st)
  rw [resetRange_eq, bind_map_left, hstep (m - q) (by omega) cont s, resetRangeMix_suffix_eq h s]

end Papers.arxiv_2506_19542
