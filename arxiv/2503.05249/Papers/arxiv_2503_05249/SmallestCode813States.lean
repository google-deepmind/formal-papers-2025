module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v5),
   https://arxiv.org/abs/2503.05249v5, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.SmallestCode813

import Mathlib.Tactic.FinCases

/-!
# Verification of Encoded `[[8, 1, 3]]` Logical Codewords

Proofs that the explicit concatenated codewords `encodedLogicalZero`, `encodedLogicalOne`, and
`encodedLogicalState` (Eq. (10) and outer states on lines 349-357 of `arXiv:2503.05249v5`) satisfy:
1. Stabilization under all seven generators `g₀, ..., g₆` (`encodedLogicalZero_mem_codespace`,
   `encodedLogicalOne_mem_codespace`, `encodedLogicalState_mem_codespace`).
2. Exact logical Pauli action (`logZ813` eigenvalues `±1`, `logX813` bit flip `|0̄⟩ ↔ |1̄⟩`).
3. Orthonormality `inner_encodedLogical` and state normalization
   `encodedLogicalState_isNormalizedState`.

## Source correspondence

- `arxiv.tex`, Section III.A (`Smallest example`, Eqs. (8)-(10),
  lines 315-358) (formalized for `arXiv:2503.05249v5`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation
open scoped InnerProductSpace Matrix

/-! ### 1. Stabilizer, Logical-Pauli, and Orthonormality Proofs for `encodedLogicalState` -/

section EncodedStateVerification

private lemma yKetAmp_pauli_factor (x z s a : Bool) :
    (if x && z then Complex.I else 1) * (if z then (bitSpin (xor x a) : ℂ) else 1) *
        yKetAmp s (xor x a) =
      (match x, z with
       | false, false => 1
       | false, true  => 1
       | true, false  => if s then -Complex.I else Complex.I
       | true, true   => if s then -1 else 1) * yKetAmp (xor (x != z) s) a := by
  cases x <;> cases z <;> cases s <;> cases a <;>
    simp [yKetAmp_def, mul_left_comm, mul_comm] <;> ring_nf <;> simp [Complex.I_sq]

private lemma yKetAmp_inner_eq (a b : Bool) :
    (∑ q : Bool, yKetAmp b q * starRingEnd ℂ (yKetAmp a q)) = if a = b then 1 else 0 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  cases a <;> cases b <;>
    simp [yKetAmp_def] <;> ring_nf <;>
    simp [hsq, Complex.I_sq] <;> ring

private lemma inner_yProdState (s t : Fin 4 → Bool) :
    ⟪yProdState s, yProdState t⟫_ℂ = if s = t then 1 else 0 := by
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, yProdState_apply, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : Fin 4) q ↦ yKetAmp (t i) q * starRingEnd ℂ (yKetAmp (s i) q)]
  simp_rw [yKetAmp_inner_eq]
  by_cases hst : s = t
  · subst hst; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    simp only [hst, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private noncomputable def pairYFactor (xq zq zr s : Bool) : ℂ :=
  if zr then -1 else match xq, zq with
    | false, false => 1
    | false, true  => 1
    | true, false  => if s then -Complex.I else Complex.I
    | true, true   => if s then -1 else 1

private lemma pairYFactor_mul (xq zq zr s a : Bool)
    (hzr : zr = true → zq = true ∧ xq = false) :
    (if xq && zq then Complex.I else 1) * (if zq then (bitSpin (xor xq a) : ℂ) else 1) *
        ((if xq && zr then Complex.I else 1) * (if zr then (bitSpin (!(xor xq a)) : ℂ) else 1)) *
        yKetAmp s (xor xq a) =
      pairYFactor xq zq zr s * yKetAmp (xor ((xq != zq) != zr) s) a := by
  cases zr
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, one_mul, Bool.bne_false]
    simpa [pairYFactor] using yKetAmp_pauli_factor xq zq s a
  · obtain ⟨rfl, rfl⟩ := hzr rfl
    cases s <;> cases a <;>
      simp [pairYFactor, yKetAmp_def, bitSpin_true, bitSpin_false]

private lemma toEuclideanLin_pauliNMat_concatLift_yProd (k : ZMod 4) (x z : Fin 8 → Bool)
    (hmatch : ∀ q : Fin 4, x (Fin.natAdd 4 q) = x (Fin.castAdd 4 q))
    (hzr : ∀ q : Fin 4, z (Fin.natAdd 4 q) = true →
      z (Fin.castAdd 4 q) = true ∧ x (Fin.castAdd 4 q) = false)
    (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat k x z) (concatLift (yProdState s)) =
      (pauliPhase k * ∏ q : Fin 4,
          pairYFactor (x (Fin.castAdd 4 q)) (z (Fin.castAdd 4 q)) (z (Fin.natAdd 4 q)) (s q)) •
        concatLift (yProdState fun q ↦
          xor ((x (Fin.castAdd 4 q) != z (Fin.castAdd 4 q)) != z (Fin.natAdd 4 q)) (s q)) := by
  ext a
  rw [toEuclideanLin_pauliNMat_apply, PiLp.smul_apply, smul_eq_mul, concatLift_apply,
    concatLift_apply]
  have hcond_iff :
      (∀ q : Fin 4,
          xor (x (Fin.natAdd 4 q)) (a (Fin.natAdd 4 q)) =
            !(xor (x (Fin.castAdd 4 q)) (a (Fin.castAdd 4 q)))) ↔
        (∀ q : Fin 4, a (Fin.natAdd 4 q) = !(a (Fin.castAdd 4 q))) := by
    refine forall_congr' fun q ↦ ?_
    rw [hmatch q]
    generalize x (Fin.castAdd 4 q) = u
    generalize a (Fin.natAdd 4 q) = v
    generalize a (Fin.castAdd 4 q) = w
    revert u v w; decide
  by_cases ha : ∀ q : Fin 4, a (Fin.natAdd 4 q) = !(a (Fin.castAdd 4 q))
  · simp only [eq_true (hcond_iff.mpr ha), eq_true ha, ↓reduceIte, yProdState_apply]
    have hprod_split :
        (∏ i : Fin 8, (if x i && z i then Complex.I else 1) *
            (if z i then (bitSpin (xor (x i) (a i)) : ℂ) else 1)) =
          ∏ q : Fin 4,
            ((if x (Fin.castAdd 4 q) && z (Fin.castAdd 4 q) then Complex.I else 1) *
              (if z (Fin.castAdd 4 q) then
                (bitSpin (xor (x (Fin.castAdd 4 q)) (a (Fin.castAdd 4 q))) : ℂ) else 1)) *
            ((if x (Fin.natAdd 4 q) && z (Fin.natAdd 4 q) then Complex.I else 1) *
              (if z (Fin.natAdd 4 q) then
                (bitSpin (!(xor (x (Fin.castAdd 4 q)) (a (Fin.castAdd 4 q)))) : ℂ) else 1)) := by
      rw [← (finSumFinEquiv (m := 4) (n := 4)).prod_comp, Fintype.prod_sum_type,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hmatch q, ha q]
      cases x (Fin.castAdd 4 q) <;> cases a (Fin.castAdd 4 q) <;> rfl
    rw [hprod_split, mul_assoc, ← Finset.prod_mul_distrib, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (pauliPhase k * ·) (Finset.prod_congr rfl fun q _ ↦ ?_)
    rw [hmatch q]
    exact pairYFactor_mul (x (Fin.castAdd 4 q)) (z (Fin.castAdd 4 q))
      (z (Fin.natAdd 4 q)) (s q) (a (Fin.castAdd 4 q)) (hzr q)
  · simp only [eq_false (mt hcond_iff.mp ha), eq_false ha, ↓reduceIte, mul_zero]

private lemma g0_yProd (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat 0
        ![false, false, true, true, false, false, true, true]
        ![true, true, false, false, false, false, false, false]) (concatLift (yProdState s)) =
      ((if s 2 then -Complex.I else Complex.I) * (if s 3 then -Complex.I else Complex.I)) •
        concatLift (yProdState fun q ↦ !(s q)) := by
  have h := toEuclideanLin_pauliNMat_concatLift_yProd 0
    ![false, false, true, true, false, false, true, true]
    ![true, true, false, false, false, false, false, false]
    (by decide) (by decide) s
  rw [h, pauliPhase_zero, one_mul, Fin.prod_univ_four]
  have hspin : (fun q : Fin 4 ↦ xor
      ((![false, false, true, true, false, false, true, true] (Fin.castAdd 4 q) !=
        ![true, true, false, false, false, false, false, false] (Fin.castAdd 4 q)) !=
        ![true, true, false, false, false, false, false, false] (Fin.natAdd 4 q)) (s q)) =
      fun q ↦ !(s q) := by
    ext q; fin_cases q <;> simp
  have hpf0 : pairYFactor
      (![false, false, true, true, false, false, true, true] (Fin.castAdd 4 (0 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.natAdd 4 (0 : Fin 4)))
      (s 0) = 1 := by simp [pairYFactor]
  have hpf1 : pairYFactor
      (![false, false, true, true, false, false, true, true] (Fin.castAdd 4 (1 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.natAdd 4 (1 : Fin 4)))
      (s 1) = 1 := by simp [pairYFactor]
  have hpf2 : pairYFactor
      (![false, false, true, true, false, false, true, true] (Fin.castAdd 4 (2 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.natAdd 4 (2 : Fin 4)))
      (s 2) = if s 2 then -Complex.I else Complex.I := by simp [pairYFactor]
  have hpf3 : pairYFactor
      (![false, false, true, true, false, false, true, true] (Fin.castAdd 4 (3 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![true, true, false, false, false, false, false, false] (Fin.natAdd 4 (3 : Fin 4)))
      (s 3) = if s 3 then -Complex.I else Complex.I := by simp [pairYFactor]
  rw [hspin, hpf0, hpf1, hpf2, hpf3, one_mul, one_mul]

private lemma g1_yProd (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat 0
        ![true, true, false, false, true, true, false, false]
        ![false, false, true, true, false, false, false, false]) (concatLift (yProdState s)) =
      ((if s 0 then -Complex.I else Complex.I) * (if s 1 then -Complex.I else Complex.I)) •
        concatLift (yProdState fun q ↦ !(s q)) := by
  have h := toEuclideanLin_pauliNMat_concatLift_yProd 0
    ![true, true, false, false, true, true, false, false]
    ![false, false, true, true, false, false, false, false]
    (by decide) (by decide) s
  rw [h, pauliPhase_zero, one_mul, Fin.prod_univ_four]
  have hspin : (fun q : Fin 4 ↦ xor
      ((![true, true, false, false, true, true, false, false] (Fin.castAdd 4 q) !=
        ![false, false, true, true, false, false, false, false] (Fin.castAdd 4 q)) !=
        ![false, false, true, true, false, false, false, false] (Fin.natAdd 4 q)) (s q)) =
      fun q ↦ !(s q) := by
    ext q; fin_cases q <;> simp
  have hpf0 : pairYFactor
      (![true, true, false, false, true, true, false, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.natAdd 4 (0 : Fin 4)))
      (s 0) = if s 0 then -Complex.I else Complex.I := by simp [pairYFactor]
  have hpf1 : pairYFactor
      (![true, true, false, false, true, true, false, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.natAdd 4 (1 : Fin 4)))
      (s 1) = if s 1 then -Complex.I else Complex.I := by simp [pairYFactor]
  have hpf2 : pairYFactor
      (![true, true, false, false, true, true, false, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.natAdd 4 (2 : Fin 4)))
      (s 2) = 1 := by simp [pairYFactor]
  have hpf3 : pairYFactor
      (![true, true, false, false, true, true, false, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![false, false, true, true, false, false, false, false] (Fin.natAdd 4 (3 : Fin 4)))
      (s 3) = 1 := by simp [pairYFactor]
  rw [hspin, hpf0, hpf1, hpf2, hpf3, mul_one, mul_one]

private lemma g2_yProd (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat 0
        ![true, false, true, false, true, false, true, false]
        ![false, true, false, true, false, false, false, false]) (concatLift (yProdState s)) =
      ((if s 0 then -Complex.I else Complex.I) * (if s 2 then -Complex.I else Complex.I)) •
        concatLift (yProdState fun q ↦ !(s q)) := by
  have h := toEuclideanLin_pauliNMat_concatLift_yProd 0
    ![true, false, true, false, true, false, true, false]
    ![false, true, false, true, false, false, false, false]
    (by decide) (by decide) s
  rw [h, pauliPhase_zero, one_mul, Fin.prod_univ_four]
  have hspin : (fun q : Fin 4 ↦ xor
      ((![true, false, true, false, true, false, true, false] (Fin.castAdd 4 q) !=
        ![false, true, false, true, false, false, false, false] (Fin.castAdd 4 q)) !=
        ![false, true, false, true, false, false, false, false] (Fin.natAdd 4 q)) (s q)) =
      fun q ↦ !(s q) := by
    ext q; fin_cases q <;> simp
  have hpf0 : pairYFactor
      (![true, false, true, false, true, false, true, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.natAdd 4 (0 : Fin 4)))
      (s 0) = if s 0 then -Complex.I else Complex.I := by simp [pairYFactor]
  have hpf1 : pairYFactor
      (![true, false, true, false, true, false, true, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.natAdd 4 (1 : Fin 4)))
      (s 1) = 1 := by simp [pairYFactor]
  have hpf2 : pairYFactor
      (![true, false, true, false, true, false, true, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.natAdd 4 (2 : Fin 4)))
      (s 2) = if s 2 then -Complex.I else Complex.I := by simp [pairYFactor]
  have hpf3 : pairYFactor
      (![true, false, true, false, true, false, true, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![false, true, false, true, false, false, false, false] (Fin.natAdd 4 (3 : Fin 4)))
      (s 3) = 1 := by simp [pairYFactor]
  rw [hspin, hpf0, hpf1, hpf2, hpf3, mul_one, mul_one]

private lemma gCDR_yProd (q₀ : Fin 4) (z : Fin 8 → Bool)
    (hz : z = fun p : Fin 8 ↦ decide (p.1 = q₀.1 ∨ p.1 = q₀.1 + 4)) (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat 2 (fun _ ↦ false) z) (concatLift (yProdState s)) =
      concatLift (yProdState s) := by
  subst hz
  have h := toEuclideanLin_pauliNMat_concatLift_yProd 2 (fun _ ↦ false)
    (fun p : Fin 8 ↦ decide (p.1 = q₀.1 ∨ p.1 = q₀.1 + 4))
    (by simp) (fun q hq ↦ by
      rw [decide_eq_true_eq] at hq
      have hval : (Fin.natAdd 4 q).1 = 4 + q.1 := by rfl
      rw [hval] at hq
      have hq0lt : q₀.1 < 4 := q₀.2
      rcases hq with hq | hq
      · omega
      · have : q = q₀ := Fin.ext (by omega)
        subst this; simp) s
  rw [h, pauliPhase_two]
  have hprod : (∏ q : Fin 4, pairYFactor false
      (decide ((Fin.castAdd 4 q).1 = q₀.1 ∨ (Fin.castAdd 4 q).1 = q₀.1 + 4))
      (decide ((Fin.natAdd 4 q).1 = q₀.1 ∨ (Fin.natAdd 4 q).1 = q₀.1 + 4)) (s q)) = -1 := by
    rw [Finset.prod_eq_single q₀]
    · simp [pairYFactor]
    · intro q _ hq
      have hqlt : q.1 < 4 := q.2
      have hq0lt : q₀.1 < 4 := q₀.2
      have hne : q.1 ≠ q₀.1 := fun heq ↦ hq (Fin.ext heq)
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      have hf1 : decide (4 + q.1 = q₀.1 ∨ 4 + q.1 = q₀.1 + 4) = false :=
        decide_eq_false (by omega)
      have hf2 : decide (q.1 = q₀.1 ∨ q.1 = q₀.1 + 4) = false :=
        decide_eq_false (by omega)
      rw [hf1, hf2]; rfl
    · intro hmem; exact absurd (Finset.mem_univ q₀) hmem
  have hspin : (fun q : Fin 4 ↦ xor ((false !=
      decide ((Fin.castAdd 4 q).1 = q₀.1 ∨ (Fin.castAdd 4 q).1 = q₀.1 + 4)) !=
      decide ((Fin.natAdd 4 q).1 = q₀.1 ∨ (Fin.natAdd 4 q).1 = q₀.1 + 4)) (s q)) = s := by
    ext q
    have hqlt : q.1 < 4 := q.2
    have hq0lt : q₀.1 < 4 := q₀.2
    have heqv : decide ((Fin.castAdd 4 q).1 = q₀.1 ∨ (Fin.castAdd 4 q).1 = q₀.1 + 4) =
        decide ((Fin.natAdd 4 q).1 = q₀.1 ∨ (Fin.natAdd 4 q).1 = q₀.1 + 4) := by
      simp only [Fin.val_castAdd, Fin.val_natAdd, decide_eq_decide]; omega
    rw [heqv]
    generalize decide ((Fin.natAdd 4 q).1 = q₀.1 ∨ (Fin.natAdd 4 q).1 = q₀.1 + 4) = b
    cases b <;> cases s q <;> decide
  rw [hprod, hspin]; norm_num

private lemma logZ813_yProd (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat 0 (fun _ ↦ false)
        ![true, true, true, true, false, false, false, false]) (concatLift (yProdState s)) =
      concatLift (yProdState fun q ↦ !(s q)) := by
  have h := toEuclideanLin_pauliNMat_concatLift_yProd 0 (fun _ ↦ false)
    ![true, true, true, true, false, false, false, false]
    (by simp) (by decide) s
  rw [h, pauliPhase_zero, one_mul, Fin.prod_univ_four]
  have hspin : (fun q : Fin 4 ↦ xor
      ((false != ![true, true, true, true, false, false, false, false] (Fin.castAdd 4 q)) !=
        ![true, true, true, true, false, false, false, false] (Fin.natAdd 4 q)) (s q)) =
      fun q ↦ !(s q) := by
    ext q; fin_cases q <;> simp
  have hpf0 : pairYFactor false
      (![true, true, true, true, false, false, false, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![true, true, true, true, false, false, false, false] (Fin.natAdd 4 (0 : Fin 4)))
      (s 0) = 1 := by simp [pairYFactor]
  have hpf1 : pairYFactor false
      (![true, true, true, true, false, false, false, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![true, true, true, true, false, false, false, false] (Fin.natAdd 4 (1 : Fin 4)))
      (s 1) = 1 := by simp [pairYFactor]
  have hpf2 : pairYFactor false
      (![true, true, true, true, false, false, false, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![true, true, true, true, false, false, false, false] (Fin.natAdd 4 (2 : Fin 4)))
      (s 2) = 1 := by simp [pairYFactor]
  have hpf3 : pairYFactor false
      (![true, true, true, true, false, false, false, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![true, true, true, true, false, false, false, false] (Fin.natAdd 4 (3 : Fin 4)))
      (s 3) = 1 := by simp [pairYFactor]
  rw [hspin, hpf0, hpf1, hpf2, hpf3, mul_one, mul_one, mul_one, one_smul]

private lemma logX813_yProd (s : Fin 4 → Bool) :
    Matrix.toEuclideanLin (pauliNMat 0
        ![false, false, false, true, false, false, false, true]
        ![false, true, true, true, false, false, false, false]) (concatLift (yProdState s)) =
      (if s 3 then (-1 : ℂ) else 1) • concatLift (yProdState ![s 0, !(s 1), !(s 2), s 3]) := by
  have h := toEuclideanLin_pauliNMat_concatLift_yProd 0
    ![false, false, false, true, false, false, false, true]
    ![false, true, true, true, false, false, false, false]
    (by decide) (by decide) s
  rw [h, pauliPhase_zero, one_mul, Fin.prod_univ_four]
  have hspin : (fun q : Fin 4 ↦ xor
      ((![false, false, false, true, false, false, false, true] (Fin.castAdd 4 q) !=
        ![false, true, true, true, false, false, false, false] (Fin.castAdd 4 q)) !=
        ![false, true, true, true, false, false, false, false] (Fin.natAdd 4 q)) (s q)) =
      ![s 0, !(s 1), !(s 2), s 3] := by
    ext q; fin_cases q <;> simp
  have hpf0 : pairYFactor
      (![false, false, false, true, false, false, false, true] (Fin.castAdd 4 (0 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.castAdd 4 (0 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.natAdd 4 (0 : Fin 4)))
      (s 0) = 1 := by simp [pairYFactor]
  have hpf1 : pairYFactor
      (![false, false, false, true, false, false, false, true] (Fin.castAdd 4 (1 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.castAdd 4 (1 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.natAdd 4 (1 : Fin 4)))
      (s 1) = 1 := by simp [pairYFactor]
  have hpf2 : pairYFactor
      (![false, false, false, true, false, false, false, true] (Fin.castAdd 4 (2 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.castAdd 4 (2 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.natAdd 4 (2 : Fin 4)))
      (s 2) = 1 := by simp [pairYFactor]
  have hpf3 : pairYFactor
      (![false, false, false, true, false, false, false, true] (Fin.castAdd 4 (3 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.castAdd 4 (3 : Fin 4)))
      (![false, true, true, true, false, false, false, false] (Fin.natAdd 4 (3 : Fin 4)))
      (s 3) = if s 3 then -1 else 1 := by simp [pairYFactor]
  rw [hspin, hpf0, hpf1, hpf2, hpf3, one_mul, one_mul, one_mul]

private lemma encodedLogicalZero_expand :
    encodedLogicalZero =
      ((Real.sqrt 2 : ℂ)⁻¹) • (concatLift (yProdState ![false, true, true, false]) +
        concatLift (yProdState ![true, false, false, true])) := by
  rw [encodedLogicalZero_def, outerZeroState_def]
  have := concatLift_linear ((Real.sqrt 2 : ℂ)⁻¹) ((Real.sqrt 2 : ℂ)⁻¹)
    (yProdState ![false, true, true, false]) (yProdState ![true, false, false, true])
  simpa [smul_add] using this

private lemma encodedLogicalOne_expand :
    encodedLogicalOne =
      ((Real.sqrt 2 : ℂ)⁻¹) • (concatLift (yProdState ![false, false, false, false]) -
        concatLift (yProdState ![true, true, true, true])) := by
  rw [encodedLogicalOne_def, outerOneState_def]
  have := concatLift_linear ((Real.sqrt 2 : ℂ)⁻¹) (-((Real.sqrt 2 : ℂ)⁻¹))
    (yProdState ![false, false, false, false]) (yProdState ![true, true, true, true])
  simpa [sub_eq_add_neg, smul_sub] using this

/-- `encodedLogicalZero` belongs to `code813.codespace`. -/
theorem encodedLogicalZero_mem_codespace : encodedLogicalZero ∈ code813.codespace := by
  rw [code813_def, dualCode_def,
    PauliStabilizerCode.mem_codespace_closure_iff _ (ofGenerators_stabilizer _ _ _ _)]
  rintro g ⟨idx, rfl⟩
  rw [encodedLogicalZero_expand, map_smul, map_add]
  have hs1 : (fun q : Fin 4 ↦ !(![false, true, true, false] q)) = ![true, false, false, true] :=
    by decide
  have hs2 : (fun q : Fin 4 ↦ !(![true, false, false, true] q)) = ![false, true, true, false] :=
    by decide
  fin_cases idx <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, dualCodeGen_two_0, coe_pauliNUnitary,
      g0_yProd, g0_yProd, hs1, hs2]
    simp [add_comm]
  · rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, dualCodeGen_two_1, coe_pauliNUnitary,
      g1_yProd, g1_yProd, hs1, hs2]
    simp [add_comm]
  · rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, dualCodeGen_two_2, coe_pauliNUnitary,
      g2_yProd, g2_yProd, hs1, hs2]
    simp [add_comm]
  · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, dualCodeGen_two_3, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· + ·)
      (gCDR_yProd 0 ![true, false, false, false, true, false, false, false] (by decide) _)
      (gCDR_yProd 0 ![true, false, false, false, true, false, false, false] (by decide) _))
  · rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, dualCodeGen_two_4, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· + ·)
      (gCDR_yProd 1 ![false, true, false, false, false, true, false, false] (by decide) _)
      (gCDR_yProd 1 ![false, true, false, false, false, true, false, false] (by decide) _))
  · rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, dualCodeGen_two_5, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· + ·)
      (gCDR_yProd 2 ![false, false, true, false, false, false, true, false] (by decide) _)
      (gCDR_yProd 2 ![false, false, true, false, false, false, true, false] (by decide) _))
  · rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, dualCodeGen_two_6, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· + ·)
      (gCDR_yProd 3 ![false, false, false, true, false, false, false, true] (by decide) _)
      (gCDR_yProd 3 ![false, false, false, true, false, false, false, true] (by decide) _))

/-- `encodedLogicalOne` belongs to `code813.codespace`. -/
theorem encodedLogicalOne_mem_codespace : encodedLogicalOne ∈ code813.codespace := by
  rw [code813_def, dualCode_def,
    PauliStabilizerCode.mem_codespace_closure_iff _ (ofGenerators_stabilizer _ _ _ _)]
  rintro g ⟨idx, rfl⟩
  rw [encodedLogicalOne_expand, map_smul, map_sub]
  have hs1 : (fun q : Fin 4 ↦ !(![false, false, false, false] q)) = ![true, true, true, true] :=
    by decide
  have hs2 : (fun q : Fin 4 ↦ !(![true, true, true, true] q)) = ![false, false, false, false] :=
    by decide
  fin_cases idx <;> dsimp only
  · rw [show (⟨0, by decide⟩ : Fin 7) = 0 from rfl, dualCodeGen_two_0, coe_pauliNUnitary,
      g0_yProd, g0_yProd, hs1, hs2]
    simp [sub_eq_add_neg, smul_add]; abel
  · rw [show (⟨1, by decide⟩ : Fin 7) = 1 from rfl, dualCodeGen_two_1, coe_pauliNUnitary,
      g1_yProd, g1_yProd, hs1, hs2]
    simp [sub_eq_add_neg, smul_add]; abel
  · rw [show (⟨2, by decide⟩ : Fin 7) = 2 from rfl, dualCodeGen_two_2, coe_pauliNUnitary,
      g2_yProd, g2_yProd, hs1, hs2]
    simp [sub_eq_add_neg, smul_add]; abel
  · rw [show (⟨3, by decide⟩ : Fin 7) = 3 from rfl, dualCodeGen_two_3, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· - ·)
      (gCDR_yProd 0 ![true, false, false, false, true, false, false, false] (by decide) _)
      (gCDR_yProd 0 ![true, false, false, false, true, false, false, false] (by decide) _))
  · rw [show (⟨4, by decide⟩ : Fin 7) = 4 from rfl, dualCodeGen_two_4, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· - ·)
      (gCDR_yProd 1 ![false, true, false, false, false, true, false, false] (by decide) _)
      (gCDR_yProd 1 ![false, true, false, false, false, true, false, false] (by decide) _))
  · rw [show (⟨5, by decide⟩ : Fin 7) = 5 from rfl, dualCodeGen_two_5, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· - ·)
      (gCDR_yProd 2 ![false, false, true, false, false, false, true, false] (by decide) _)
      (gCDR_yProd 2 ![false, false, true, false, false, false, true, false] (by decide) _))
  · rw [show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, dualCodeGen_two_6, coe_pauliNUnitary]
    exact congrArg (((Real.sqrt 2 : ℂ)⁻¹) • ·) (congrArg₂ (· - ·)
      (gCDR_yProd 3 ![false, false, false, true, false, false, false, true] (by decide) _)
      (gCDR_yProd 3 ![false, false, false, true, false, false, false, true] (by decide) _))

/-- Every encoded state `encodedLogicalState α β` belongs to `code813.codespace`. -/
theorem encodedLogicalState_mem_codespace (α β : ℂ) :
    encodedLogicalState α β ∈ code813.codespace := by
  rw [encodedLogicalState_eq_linear_comb]
  exact code813.codespace.add_mem (code813.codespace.smul_mem α encodedLogicalZero_mem_codespace)
    (code813.codespace.smul_mem β encodedLogicalOne_mem_codespace)

/-- Action of `logZ813 0` on `|0̄⟩`: eigenvalue `+1`. -/
theorem logZ813_encodedLogicalZero :
    Matrix.toEuclideanLin (((logZ813 0 : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ)) encodedLogicalZero = encodedLogicalZero := by
  rw [logZ813_def, coe_pauliNUnitary, encodedLogicalZero_expand, map_smul, map_add,
    logZ813_yProd, logZ813_yProd]
  have hs1 : (fun q : Fin 4 ↦ !(![false, true, true, false] q)) = ![true, false, false, true] :=
    by decide
  have hs2 : (fun q : Fin 4 ↦ !(![true, false, false, true] q)) = ![false, true, true, false] :=
    by decide
  rw [hs1, hs2, add_comm]

/-- Action of `logZ813 0` on `|1̄⟩`: eigenvalue `-1`. -/
theorem logZ813_encodedLogicalOne :
    Matrix.toEuclideanLin (((logZ813 0 : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ)) encodedLogicalOne = -encodedLogicalOne := by
  rw [logZ813_def, coe_pauliNUnitary, encodedLogicalOne_expand, map_smul, map_sub,
    logZ813_yProd, logZ813_yProd]
  have hs1 : (fun q : Fin 4 ↦ !(![false, false, false, false] q)) = ![true, true, true, true] :=
    by decide
  have hs2 : (fun q : Fin 4 ↦ !(![true, true, true, true] q)) = ![false, false, false, false] :=
    by decide
  rw [hs1, hs2, ← smul_neg, neg_sub]

/-- Action of `logX813 0` on `|0̄⟩`: flips `|0̄⟩ ↦ |1̄⟩`. -/
theorem logX813_encodedLogicalZero :
    Matrix.toEuclideanLin (((logX813 0 : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ)) encodedLogicalZero = encodedLogicalOne := by
  rw [logX813_def, coe_pauliNUnitary, encodedLogicalZero_expand, encodedLogicalOne_expand,
    map_smul, map_add, logX813_yProd, logX813_yProd]
  simp [sub_eq_add_neg]

/-- Action of `logX813 0` on `|1̄⟩`: flips `|1̄⟩ ↦ |0̄⟩`. -/
theorem logX813_encodedLogicalOne :
    Matrix.toEuclideanLin (((logX813 0 : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ)) encodedLogicalOne = encodedLogicalZero := by
  have hsq : ((logX813 0 : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ) *
      ((logX813 0 : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ) = 1 := by
    have hmul : logX813 0 * logX813 0 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, logX813_def, (pauliNUnitary_mul_self_eq_one_iff 0 _ _).mpr (Or.inl rfl)]
      rfl
    have hcoe := congrArg (fun u : pauliQubitGroup 8 ↦
      ((u : Matrix.unitaryGroup (Fin 8 → Bool) ℂ) :
        Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℂ)) hmul
    simpa [Subgroup.coe_mul, Subgroup.coe_one, Matrix.UnitaryGroup.one_val] using hcoe
  rw [← logX813_encodedLogicalZero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2, hsq,
    Matrix.toLpLin_one 2, LinearMap.id_apply]

private lemma inner_concatLift (ψ φ : QubitSpace 4) :
    ⟪concatLift ψ, concatLift φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let liftFun : (Fin 4 → Bool) → (Fin 8 → Bool) :=
    fun a i ↦ Sum.elim a (fun q ↦ !(a q)) ((finSumFinEquiv (m := 4) (n := 4)).symm i)
  have hleft : ∀ a (q : Fin 4), liftFun a (Fin.castAdd 4 q) = a q := fun a q ↦ by
    dsimp only [liftFun]
    rw [show Fin.castAdd 4 q = finSumFinEquiv (Sum.inl q) from
      (finSumFinEquiv_apply_left (m := 4) (n := 4) q).symm, Equiv.symm_apply_apply]
    rfl
  have hright : ∀ a (q : Fin 4), liftFun a (Fin.natAdd 4 q) = !(a q) := fun a q ↦ by
    dsimp only [liftFun]
    rw [show Fin.natAdd 4 q = finSumFinEquiv (Sum.inr q) from
      (finSumFinEquiv_apply_right (m := 4) (n := 4) q).symm, Equiv.symm_apply_apply]
    rfl
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  let S : Finset (Fin 8 → Bool) :=
    Finset.univ.filter fun x : Fin 8 → Bool ↦
      ∀ q : Fin 4, x (Fin.natAdd 4 q) = !(x (Fin.castAdd 4 q))
  have hzero : ∀ x ∉ S,
      (concatLift φ).ofLp x * starRingEnd ℂ ((concatLift ψ).ofLp x) = 0 := fun x hx ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [concatLift_apply, eq_false hx, ↓reduceIte, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ hzero x hx]
  refine Finset.sum_bij (fun x _ q ↦ x (Fin.castAdd 4 q)) (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun a _ ↦ ⟨liftFun a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun q ↦ by rw [hleft, hright]⟩, funext fun q ↦ hleft a q⟩) (fun x hx ↦ ?_)
  · have hx1 := (Finset.mem_filter.mp hx₁).2
    have hx2 := (Finset.mem_filter.mp hx₂).2
    ext i
    rcases (finSumFinEquiv (m := 4) (n := 4)).surjective i with ⟨j, rfl⟩
    cases j with
    | inl q => rw [finSumFinEquiv_apply_left]; exact congrFun heq q
    | inr q => rw [finSumFinEquiv_apply_right, hx1 q, hx2 q, congrFun heq q]
  · have hx' := (Finset.mem_filter.mp hx).2
    simp only [concatLift_apply, eq_true hx', ↓reduceIte]

/-- Orthonormality of `{|0̄⟩, |1̄⟩}` and normalization criterion `‖α‖^2 + ‖β‖^2 = 1` for
`encodedLogicalState α β`. -/
theorem inner_encodedLogical :
    ⟪encodedLogicalZero, encodedLogicalZero⟫_ℂ = 1 ∧
      ⟪encodedLogicalOne, encodedLogicalOne⟫_ℂ = 1 ∧
      ⟪encodedLogicalZero, encodedLogicalOne⟫_ℂ = 0 := by
  have hinv2 : (starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne01 : (![false, true, true, false] : Fin 4 → Bool) ≠ ![true, false, false, true] :=
    by decide
  have hne23 : (![false, false, false, false] : Fin 4 → Bool) ≠ ![true, true, true, true] :=
    by decide
  have h00 : ⟪encodedLogicalZero, encodedLogicalZero⟫_ℂ = 1 := by
    rw [encodedLogicalZero_def, inner_concatLift, outerZeroState_def, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, inner_add_right, inner_yProdState,
      inner_yProdState, inner_yProdState, inner_yProdState]
    simp only [↓reduceIte, hne01, hne01.symm, add_zero, zero_add]
    rw [← mul_assoc, hinv2]; norm_num
  have h11 : ⟪encodedLogicalOne, encodedLogicalOne⟫_ℂ = 1 := by
    rw [encodedLogicalOne_def, inner_concatLift, outerOneState_def, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, inner_yProdState,
      inner_yProdState, inner_yProdState, inner_yProdState]
    simp only [↓reduceIte, hne23, hne23.symm, sub_zero, zero_sub, sub_neg_eq_add]
    rw [← mul_assoc, hinv2]; norm_num
  have h01 : ⟪encodedLogicalZero, encodedLogicalOne⟫_ℂ = 0 := by
    rw [encodedLogicalZero_def, encodedLogicalOne_def, inner_concatLift, outerZeroState_def,
      outerOneState_def, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, inner_yProdState, inner_yProdState, inner_yProdState, inner_yProdState]
    have d1 : (![false, true, true, false] : Fin 4 → Bool) ≠ ![false, false, false, false] :=
      by decide
    have d2 : (![false, true, true, false] : Fin 4 → Bool) ≠ ![true, true, true, true] :=
      by decide
    have d3 : (![true, false, false, true] : Fin 4 → Bool) ≠ ![false, false, false, false] :=
      by decide
    have d4 : (![true, false, false, true] : Fin 4 → Bool) ≠ ![true, true, true, true] :=
      by decide
    simp [d1, d2, d3, d4]
  exact ⟨h00, h11, h01⟩

/-- If `‖α‖^2 + ‖β‖^2 = 1`, then `encodedLogicalState α β` is a normalized state. -/
theorem encodedLogicalState_isNormalizedState {α β : ℂ} (hnorm : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    IsNormalizedState (encodedLogicalState α β) := by
  obtain ⟨h00, h11, h01⟩ := inner_encodedLogical
  have h10 : ⟪encodedLogicalOne, encodedLogicalZero⟫_ℂ = 0 := by
    rw [← inner_conj_symm, h01, map_zero]
  rw [isNormalizedState_iff, norm_eq_sqrt_re_inner (𝕜 := ℂ), encodedLogicalState_eq_linear_comb,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
    inner_smul_right, h00, h01, h10, h11]
  simp only [mul_one, mul_zero, add_zero, zero_add, Complex.conj_mul', ← Complex.ofReal_pow,
    RCLike.re_to_complex, map_add, Complex.ofReal_re, hnorm, Real.sqrt_one]

end EncodedStateVerification

end Papers.arxiv_2503_05249
