module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17623.TranscriptTreeBridges
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interactive Aggregated Range Proof Reduction (Algorithm 6)

Formalizes Algorithm 6 (`main.tex:719-746`) as a plain-model
`Cslib.Interactive.Reduction`, including:
* padded bivariate error polynomial `rangeErrorPolyFull`, zero-on-grid extraction
  (`forall_range_of_rangeErrorPolyFull_eq_zero`, `rangeErrorPolyFull_eq_zero_of_grid`), and
  Schwartz–Zippel bound over `Fˣ × F` (`rangeProof_full_soundness_bound_units`);
* `rangeProofReduction` and its zero-error completeness (`rangeProofReduction_complete`);
* computable `Type`-level special-soundness extractors (`rangeProofExtract`,
  `rangeProofReduction_sound_of_span`) over arbitrary `[AddCommGroup G] [Module F G]` given an
  explicit generator-span witness `P = vectorCommit (prm.gM ∘ finToClog) v` (verbatim
  Algorithm 6 fails to enforce `P ∈ span(gM)`, see `ProtocolRefutations.lean` and the repaired
  unconditional protocol in `PureIpaAndRepairedPrimitives.lean`), returning either an in-range
  witness `vals j < 2^n` or an explicit `RangeProofDLogRelTuple prm`;
* computable bridges from accepting `RangeProofIpaCheats` transcript trees to
  `RangeProofDLogRelTuple` (`rangeProofIpaCheatsPairExtract`,
  `rangeProofIpaCheats_pair_implies_dlogRel`, `rangeProofIpaCheatsTreeExtract`,
  `rangeProofIpaCheats_tree_implies_dlogRel`);
* communication and operation counts (`rangeProofCommElems`, `rangeProofProverOps`,
  `rangeProofVerifierOps`) and `O(log(mn))` / `O(mn)` upper bounds.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-- Left padded masked vector for arbitrary committed `aL` on `Fin (2 ^ Nat.clog 2 (m * n))`. -/
@[expose] noncomputable def rangeFullL {m n : ℕ} {F : Type*} [Ring F]
    (aL : Fin (2 ^ Nat.clog 2 (m * n)) → F) (z : F) :
    Fin (2 ^ Nat.clog 2 (m * n)) → F :=
  fun i => if i.val < m * n then aL i - z else aL i

/-- Right padded masked vector for arbitrary committed `aR` on `Fin (2 ^ Nat.clog 2 (m * n))`. -/
@[expose] noncomputable def rangeFullR {m n : ℕ} {F : Type*} [Ring F]
    (aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (y z : F) :
    Fin (2 ^ Nat.clog 2 (m * n)) → F :=
  fun i =>
    if h : i.val < m * n then
      let jb := finProdFinEquiv.symm ⟨i.val, h⟩
      y ^ i.val * (aR i + z) + z ^ (jb.1.val + 2) * (2 : F) ^ jb.2.val
    else y ^ i.val * aR i

/-- Full padded bivariate error polynomial extending `rangeErrorPoly` with `Y^i` terms on padding
indices `i ≥ m * n`. -/
@[expose] noncomputable def rangeErrorPolyFull {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F) : MvPolynomial (Fin 2) F :=
  rangeErrorPoly (aL ∘ finToClog ∘ finProdFinEquiv) (aR ∘ finToClog ∘ finProdFinEquiv) v +
    ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => m * n ≤ i.val),
      monomial (Finsupp.single (0 : Fin 2) i.val) (aL i * aR i)

/-- Evaluation of `rangeErrorPolyFull` at `![y, z]` equals the inner-product discrepancy
`⟨rangeFullL aL z, rangeFullR aR y z⟩ - rangeT n y z v`. -/
theorem eval_rangeErrorPolyFull {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F) (y z : F) :
    MvPolynomial.eval ![y, z] (rangeErrorPolyFull aL aR v) =
      vecInner (rangeFullL aL z) (rangeFullR aR y z) - rangeT n y z v := by
  classical
  let aL_t : Fin m × Fin n → F := aL ∘ finToClog ∘ finProdFinEquiv
  let aR_t : Fin m × Fin n → F := aR ∘ finToClog ∘ finProdFinEquiv
  have hpart :
      vecInner (rangeFullL aL z) (rangeFullR aR y z) =
        vecInner (rangeL aL_t z) (rangeR aR_t y z) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => m * n ≤ i.val),
            (aL i * aR i) * y ^ i.val := by
    simp only [vecInner_def]
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => i.val < m * n)
      (fun i => rangeFullL aL z i * rangeFullR aR y z i)).symm
    rw [hsplit]
    congr 1
    · refine (Finset.sum_bij (fun jb _ => finToClog (finProdFinEquiv jb)) ?_ ?_ ?_ ?_).symm
      · intro jb _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, finToClog_val]
        exact (finProdFinEquiv jb).isLt
      · intro jb₁ _ jb₂ _ heq
        apply finProdFinEquiv.injective
        exact Fin.ext (by simpa only [finToClog_val] using congrArg Fin.val heq)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨finProdFinEquiv.symm ⟨i.val, hi⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change (finProdFinEquiv (finProdFinEquiv.symm ⟨i.val, hi⟩)).val = i.val
        rw [Equiv.apply_symm_apply]
      · intro jb _
        have hlt : (finProdFinEquiv jb).val < m * n := (finProdFinEquiv jb).isLt
        have hidx : finProdFinEquiv.symm ⟨(finProdFinEquiv jb).val, hlt⟩ = jb := by
          rw [Fin.eta, Equiv.symm_apply_apply]
        simp only [rangeFullL, rangeFullR, finToClog_val, hlt, ↓reduceIte, ↓reduceDIte, hidx,
          rangeL_apply, rangeR_apply, yPowVec_apply, aL_t, aR_t, Function.comp_apply]
    · have hfilter :
          Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => ¬ i.val < m * n) =
            Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => m * n ≤ i.val) := by
        ext i; simp [not_lt]
      rw [hfilter]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnotlt : ¬ i.val < m * n := not_lt.mpr hi
      simp only [rangeFullL, rangeFullR, hnotlt, ↓reduceIte, ↓reduceDIte]
      ring
  rw [rangeErrorPolyFull, map_add, eval_rangeErrorPoly, hpart, map_sum]
  have hsum :
      ∑ x ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => m * n ≤ i.val),
        MvPolynomial.eval ![y, z] (monomial (Finsupp.single (0 : Fin 2) x.val) (aL x * aR x)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => m * n ≤ i.val),
        (aL i * aR i) * y ^ i.val := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [eval_monomial, Finsupp.prod_single_index]
  rw [hsum]
  ring

private theorem coeff_extra_eq_zero {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (d : Fin 2 →₀ ℕ)
    (hd : d 1 ≠ 0 ∨ d 0 < m * n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => m * n ≤ i.val),
      monomial (Finsupp.single (0 : Fin 2) i.val) (aL i * aR i)).coeff d = 0 := by
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [MvPolynomial.coeff_monomial]
  split_ifs with heq
  · exfalso
    rcases hd with h1 | h0
    · apply h1
      rw [← heq]
      simp
    · have : d 0 = i.val := by rw [← heq]; simp
      omega
  · rfl

/-- If `rangeErrorPolyFull aL aR v = 0`, then every entry `v j` is the field cast of an integer
strictly below `2^n`. -/
theorem forall_range_of_rangeErrorPolyFull_eq_zero {m n : ℕ} {F : Type} [Field F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F)
    (h0 : rangeErrorPolyFull aL aR v = 0) :
    ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F) := by
  let aL_t : Fin m × Fin n → F := aL ∘ finToClog ∘ finProdFinEquiv
  let aR_t : Fin m × Fin n → F := aR ∘ finToClog ∘ finProdFinEquiv
  have hcoeff_extra : ∀ d : Fin 2 →₀ ℕ, d 1 ≠ 0 ∨ d 0 < m * n →
      (rangeErrorPoly aL_t aR_t v).coeff d = 0 := by
    intro d hd
    have hsum0 := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff d) h0
    rw [rangeErrorPolyFull, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      coeff_extra_eq_zero aL aR d hd, add_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at hsum0
    exact hsum0
  have h1 : ∀ k : Fin m × Fin n, aL_t k - aR_t k - 1 = 0 := by
    intro k
    have hc := hcoeff_extra (Finsupp.single 0 (finProdFinEquiv k).val + Finsupp.single 1 1)
      (Or.inl (by simp [Finsupp.add_apply]))
    rw [rangeErrorPoly_def] at hc
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hc
    have hs1 : ∑ x : Fin m × Fin n, (if Finsupp.single (0 : Fin 2) (finProdFinEquiv x).val =
        Finsupp.single 0 (finProdFinEquiv k).val + Finsupp.single 1 1
        then aL_t x * aR_t x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr (fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this)
    have hs3 : ∑ j : Fin m, (if Finsupp.single (1 : Fin 2) (j.val + 2) =
        Finsupp.single 0 (finProdFinEquiv k).val + Finsupp.single 1 1
        then (∑ b : Fin n, aL_t (j, b) * (2 : F) ^ b.val) - v j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr (fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this)
    have hs2 : ∑ x : Fin m × Fin n, (if Finsupp.single (0 : Fin 2) (finProdFinEquiv x).val +
        Finsupp.single (1 : Fin 2) 1 = Finsupp.single 0 (finProdFinEquiv k).val +
        Finsupp.single 1 1 then aL_t x - aR_t x - 1 else 0) = aL_t k - aR_t k - 1 :=
      (Finset.sum_eq_single k (fun x _ hx => ite_eq_right_iff.mpr (fun h =>
        False.elim (hx (finProdFinEquiv.injective (Fin.ext (by
          simpa using congrFun (congrArg DFunLike.coe h) 0))))))
        (fun hk => absurd (Finset.mem_univ _) hk)).trans (by simp)
    simpa only [hs1, hs2, hs3, zero_add, add_zero] using hc
  have h2 : ∀ k : Fin m × Fin n, aL_t k * aR_t k = 0 := by
    intro k
    have hc := hcoeff_extra (Finsupp.single 0 (finProdFinEquiv k).val)
      (Or.inr (by simpa only [Finsupp.single_apply, ite_true] using (finProdFinEquiv k).isLt))
    rw [rangeErrorPoly_def] at hc
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hc
    have hs2 : ∑ x : Fin m × Fin n, (if Finsupp.single (0 : Fin 2) (finProdFinEquiv x).val +
        Finsupp.single (1 : Fin 2) 1 = Finsupp.single 0 (finProdFinEquiv k).val
        then aL_t x - aR_t x - 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr (fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this)
    have hs3 : ∑ j : Fin m, (if Finsupp.single (1 : Fin 2) (j.val + 2) =
        Finsupp.single 0 (finProdFinEquiv k).val
        then (∑ b : Fin n, aL_t (j, b) * (2 : F) ^ b.val) - v j else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => ite_eq_right_iff.mpr (fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this)
    have hs1 : ∑ x : Fin m × Fin n, (if Finsupp.single (0 : Fin 2) (finProdFinEquiv x).val =
        Finsupp.single 0 (finProdFinEquiv k).val then aL_t x * aR_t x else 0) =
        aL_t k * aR_t k :=
      (Finset.sum_eq_single k (fun x _ hx => ite_eq_right_iff.mpr (fun h =>
        False.elim (hx (finProdFinEquiv.injective (Fin.ext (by
          simpa using congrFun (congrArg DFunLike.coe h) 0))))))
        (fun hk => absurd (Finset.mem_univ _) hk)).trans (by simp)
    simpa only [hs1, hs2, hs3, add_zero] using hc
  have h3 : ∀ j : Fin m, ∑ b : Fin n, aL_t (j, b) * (2 : F) ^ b.val = v j := by
    intro j
    have hc := hcoeff_extra (Finsupp.single 1 (j.val + 2)) (Or.inl (by simp))
    rw [rangeErrorPoly_def] at hc
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial] at hc
    have hs1 : ∑ x : Fin m × Fin n, (if Finsupp.single (0 : Fin 2) (finProdFinEquiv x).val =
        Finsupp.single 1 (j.val + 2) then aL_t x * aR_t x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr (fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this)
    have hs2 : ∑ x : Fin m × Fin n, (if Finsupp.single (0 : Fin 2) (finProdFinEquiv x).val +
        Finsupp.single (1 : Fin 2) 1 = Finsupp.single 1 (j.val + 2)
        then aL_t x - aR_t x - 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right_iff.mpr (fun h => by
        have := congrFun (congrArg DFunLike.coe h) 1; simp at this)
    have hs3 : ∑ j' : Fin m, (if Finsupp.single (1 : Fin 2) (j'.val + 2) =
        Finsupp.single 1 (j.val + 2)
        then (∑ b : Fin n, aL_t (j', b) * (2 : F) ^ b.val) - v j' else 0) =
        (∑ b : Fin n, aL_t (j, b) * (2 : F) ^ b.val) - v j :=
      (Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right_iff.mpr (fun h =>
        False.elim (hj' (Fin.ext (by simpa using congrFun (congrArg DFunLike.coe h) 1)))))
        (fun hk => absurd (Finset.mem_univ _) hk)).trans (by simp)
    rw [hs1, hs2, hs3, zero_add, zero_add] at hc
    exact sub_eq_zero.mp hc
  intro j
  have hbits : ∀ b : Fin n, aL_t (j, b) = 0 ∨ aL_t (j, b) = 1 := by
    intro b
    have hmul := h2 (j, b)
    have hsub := h1 (j, b)
    have hsq : aL_t (j, b) * (aL_t (j, b) - 1) = 0 := by
      linear_combination hmul + aL_t (j, b) * hsub
    rcases mul_eq_zero.mp hsq with hb | hb
    · exact Or.inl hb
    · exact Or.inr (sub_eq_zero.mp hb)
  obtain ⟨x, hxlt, hxeq⟩ := exists_nat_lt_pow_of_bit_decomp hbits
  exact ⟨x, hxlt, (h3 j).symm.trans hxeq.symm⟩

private theorem degreeOf_zero_rangeErrorPolyFull_lt {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F) :
    (rangeErrorPolyFull aL aR v).degreeOf 0 < 2 ^ Nat.clog 2 (m * n) := by
  have hpos : 0 < 2 ^ Nat.clog 2 (m * n) := Nat.pow_pos (by decide)
  rw [MvPolynomial.degreeOf_lt_iff hpos]
  intro d hd
  rw [rangeErrorPolyFull, rangeErrorPoly_def] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd1 | hd4
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hd1) with hd12 | hd3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hd12) with hd1' | hd2'
      · obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd1')
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)]
        simp only [Finsupp.single_eq_same]
        exact lt_of_lt_of_le (finProdFinEquiv k).isLt (Nat.le_pow_clog (by decide) (m * n))
      · obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd2')
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
        exact lt_of_lt_of_le (finProdFinEquiv k).isLt (Nat.le_pow_clog (by decide) (m * n))
    · obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd3)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmj)]
      simpa only [Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using hpos
  · obtain ⟨i, _, hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd4)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmi)]
    simpa only [Finsupp.single_eq_same] using i.isLt

private theorem degreeOf_one_rangeErrorPolyFull_lt {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F) :
    (rangeErrorPolyFull aL aR v).degreeOf 1 < m + 2 := by
  rw [MvPolynomial.degreeOf_lt_iff (Nat.succ_pos _)]
  intro d hd
  rw [rangeErrorPolyFull, rangeErrorPoly_def] at hd
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd1 | hd4
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hd1) with hd12 | hd3
    · rcases Finset.mem_union.mp (MvPolynomial.support_add hd12) with hd1' | hd2'
      · obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd1')
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)]
        simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        exact Nat.succ_pos _
      · obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd2')
        rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmk)]
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_same, zero_add]
        omega
    · obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd3)
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmj)]
      simp only [Finsupp.single_eq_same]
      have hj := j.isLt
      omega
  · obtain ⟨i, _, hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd4)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hmi)]
    simp only [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact Nat.succ_pos _

/-- If `rangeErrorPolyFull aL aR v` vanishes on a `(2 ^ Nat.clog 2 (m * n)) × (m + 2)` grid
of distinct challenges `(ys, zs)`, then `rangeErrorPolyFull aL aR v = 0`. -/
theorem rangeErrorPolyFull_eq_zero_of_grid {m n : ℕ} {F : Type} [Field F]
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F)
    (ys : Fin (2 ^ Nat.clog 2 (m * n)) → Fˣ) (hys : Function.Injective ys)
    (zs : Fin (m + 2) → F) (hzs : Function.Injective zs)
    (heval : ∀ iy iz, MvPolynomial.eval ![(ys iy : F), zs iz] (rangeErrorPolyFull aL aR v) = 0) :
    rangeErrorPolyFull aL aR v = 0 := by
  classical
  let S : Fin 2 → Finset F :=
    ![Finset.univ.image (fun iy => (ys iy : F)), Finset.univ.image zs]
  have hcard0 : (S 0).card = 2 ^ Nat.clog 2 (m * n) := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ (fun a b h => hys (Units.ext h)), Finset.card_fin]
  have hcard1 : (S 1).card = m + 2 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hzs, Finset.card_fin]
  have hdeg : ∀ i : Fin 2, (rangeErrorPolyFull aL aR v).degreeOf i < (S i).card := by
    intro i
    fin_cases i
    · simpa [hcard0] using degreeOf_zero_rangeErrorPolyFull_lt aL aR v
    · simpa [hcard1] using degreeOf_one_rangeErrorPolyFull_lt aL aR v
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (rangeErrorPolyFull aL aR v) S hdeg
    fun x hx => ?_
  have hx0 : x 0 ∈ Finset.univ.image (fun iy => (ys iy : F)) := by simpa [S] using hx 0
  have hx1 : x 1 ∈ Finset.univ.image zs := by simpa [S] using hx 1
  obtain ⟨iy, _, hiy⟩ := Finset.mem_image.mp hx0
  obtain ⟨iz, _, hiz⟩ := Finset.mem_image.mp hx1
  have hvec : ![(ys iy : F), zs iz] = x := by
    funext k; fin_cases k <;> simp [hiy, hiz]
  rw [← hvec]
  exact heval iy iz

/-- Schwartz–Zippel bound for `rangeErrorPolyFull` over `(Fˣ × F)`: if some `v j` is not in
`[0, 2^n)`, the inner-product check passes with probability at most
`max (2 ^ Nat.clog 2 (m * n)) (m + 1) / (|F| - 1)`. -/
theorem rangeProof_full_soundness_bound_units {m n : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) (v : Fin m → F)
    (hbad : ¬ ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fˣ × F)).toOuterMeasure
        {yz : Fˣ × F |
          vecInner (rangeFullL aL yz.2) (rangeFullR aR (yz.1 : F) yz.2) =
            rangeT n (yz.1 : F) yz.2 v} ≤
      ((max (2 ^ Nat.clog 2 (m * n)) (m + 1) : ℕ) : ℝ≥0∞) /
        (Fintype.card F - 1 : ℕ) := by
  classical
  have hne : rangeErrorPolyFull aL aR v ≠ 0 := fun h0 =>
    hbad (forall_range_of_rangeErrorPolyFull_eq_zero aL aR v h0)
  have hdeg : (rangeErrorPolyFull aL aR v).totalDegree ≤ max (2 ^ Nat.clog 2 (m * n)) (m + 1) := by
    let aL_t : Fin m × Fin n → F := aL ∘ finToClog ∘ finProdFinEquiv
    let aR_t : Fin m × Fin n → F := aR ∘ finToClog ∘ finProdFinEquiv
    rw [rangeErrorPolyFull]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · exact le_trans (totalDegree_rangeErrorPoly_le aL_t aR_t v)
        (max_le (le_trans (Nat.le_pow_clog (by decide : 1 < 2) (m * n)) (le_max_left _ _))
          (le_max_right _ _))
    · refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
      refine le_trans (totalDegree_monomial_le _ _) ?_
      simp only [Finsupp.sum_single_index, id_eq]
      exact le_trans (Nat.le_of_lt i.isLt) (le_max_left _ _)
  have hcount :
      (Finset.univ.filter fun yz : Fin 2 → F =>
        MvPolynomial.eval yz (rangeErrorPolyFull aL aR v) = 0).card * Fintype.card F ≤
      max (2 ^ Nat.clog 2 (m * n)) (m + 1) * Fintype.card F ^ 2 :=
    MvPolynomial.card_filter_eval_eq_zero_mul_card_le hne hdeg
  have hle_fin2 :
      (Finset.univ.filter fun yz : Fˣ × F =>
        vecInner (rangeFullL aL yz.2) (rangeFullR aR (yz.1 : F) yz.2) =
          rangeT n (yz.1 : F) yz.2 v).card ≤
      (Finset.univ.filter fun yz : Fin 2 → F =>
        MvPolynomial.eval yz (rangeErrorPolyFull aL aR v) = 0).card := by
    refine Finset.card_le_card_of_injOn (fun yz => ![(yz.1 : F), yz.2]) ?_ ?_
    · intro yz hyz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hyz ⊢
      rw [eval_rangeErrorPolyFull, hyz, sub_self]
    · intro yz₁ _ yz₂ _ h
      have h0 : (yz₁.1 : F) = (yz₂.1 : F) := congrFun h 0
      have h1 : yz₁.2 = yz₂.2 := congrFun h 1
      exact Prod.ext (Units.ext h0) h1
  have hcard_units : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hF_pos : 1 < Fintype.card F := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  have hcard_prod : Fintype.card (Fˣ × F) = (Fintype.card F - 1) * Fintype.card F := by
    rw [Fintype.card_prod, hcard_units]
  have hcount_units :
      (Finset.univ.filter fun yz : Fˣ × F =>
        vecInner (rangeFullL aL yz.2) (rangeFullR aR (yz.1 : F) yz.2) =
          rangeT n (yz.1 : F) yz.2 v).card ≤
      max (2 ^ Nat.clog 2 (m * n)) (m + 1) * Fintype.card F := by
    have hc1 :
        (Finset.univ.filter fun yz : Fin 2 → F =>
          MvPolynomial.eval yz (rangeErrorPolyFull aL aR v) = 0).card * Fintype.card F ≤
        (max (2 ^ Nat.clog 2 (m * n)) (m + 1) * Fintype.card F) * Fintype.card F := by
      calc
        _ ≤ max (2 ^ Nat.clog 2 (m * n)) (m + 1) * Fintype.card F ^ 2 := hcount
        _ = (max (2 ^ Nat.clog 2 (m * n)) (m + 1) * Fintype.card F) * Fintype.card F := by ring
    exact le_trans hle_fin2 (Nat.le_of_mul_le_mul_right hc1 Fintype.card_pos)
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, hcard_prod]
  have hm1_pos : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt hF_pos
  have hden_ne_zero : (((Fintype.card F - 1) * Fintype.card F : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hm1_pos.ne' Fintype.card_ne_zero)
  have hden_ne_top : (((Fintype.card F - 1) * Fintype.card F : ℕ) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.natCast_ne_top _
  have hm1_ne_zero : ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hm1_pos.ne'
  have hm1_ne_top : ((Fintype.card F - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hden_ne_zero) (Or.inl hden_ne_top),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hm1_ne_zero) (Or.inl hm1_ne_top)]
  have hnat :
      (Finset.univ.filter fun yz : Fˣ × F =>
        vecInner (rangeFullL aL yz.2) (rangeFullR aR (yz.1 : F) yz.2) =
          rangeT n (yz.1 : F) yz.2 v).card * (Fintype.card F - 1) ≤
      max (2 ^ Nat.clog 2 (m * n)) (m + 1) * ((Fintype.card F - 1) * Fintype.card F) := by
    calc
      _ ≤ (max (2 ^ Nat.clog 2 (m * n)) (m + 1) * Fintype.card F) * (Fintype.card F - 1) :=
        Nat.mul_le_mul_right _ hcount_units
      _ = max (2 ^ Nat.clog 2 (m * n)) (m + 1) * ((Fintype.card F - 1) * Fintype.card F) := by ring
  simpa only [Set.mem_ofPred_eq, Nat.cast_mul] using (Nat.cast_le (α := ℝ≥0∞)).mpr hnat

/-- Context carried across the challenge and IPA phases of Algorithm 6. -/
structure RangeProofCtx (m n : ℕ) (F : Type) [Monoid F] (G : Type) where
  /-- Input commitment `P = g_m^v`. -/
  P : G
  /-- Prover's bit commitment `A = g_{mn}^{a_L} h_{mn}^{a_R}`. -/
  A : G
  /-- Nonzero challenge `y ∈ Fˣ`. -/
  y : Fˣ
  /-- Challenge `z ∈ F`. -/
  z : F
  /-- Claimed polynomial evaluation `q(z) = ⟨z^m, v⟩`. -/
  q : F

/-- Protocol specification of Algorithm 6 (`main.tex:719-746`). -/
@[reducible, expose] def rangeProofSpec (F G : Type) [Monoid F] (m n : ℕ) : Spec :=
  ([.prover G (OracleInterface.full G), .verifier (Fˣ × F),
      .prover F (OracleInterface.full F)] ++
    ipaSpec F G (Nat.clog 2 m)) ++ ([] ++ ipaSpec F G (Nat.clog 2 (m * n)))

/-- Witness relation for `rangeProofReduction`: bit-width bounded integer values
`vals : Fin m → ℕ`. -/
@[expose] def rangeProofInRel {m n : ℕ} {F G : Type} [CommRing F] [AddCommMonoid G] [Module F G]
    (g_m : Fin (2 ^ Nat.clog 2 m) → G) : G → (Fin m → ℕ) → Prop :=
  fun P vals =>
    P = vectorCommit (g_m ∘ finToClog) (fun j => (vals j : F)) ∧ ∀ j, vals j < 2 ^ n

/-- Generators bundle for Algorithm 6. -/
structure RangeProofParams (m n : ℕ) (G : Type) where
  /-- Left generators for `v ∈ F^m`. -/
  gM : Fin (2 ^ Nat.clog 2 m) → G
  /-- Right generators for `z^m ∈ F^m`. -/
  hM : Fin (2 ^ Nat.clog 2 m) → G
  /-- Left generators for `(a_L, ℓ) ∈ F^{mn}`. -/
  gMN : Fin (2 ^ Nat.clog 2 (m * n)) → G
  /-- Right generators for `(a_R, r) ∈ F^{mn}`. -/
  hMN : Fin (2 ^ Nat.clog 2 (m * n)) → G
  /-- Base generator `u`. -/
  u : G

/-- Phase 1 of Algorithm 6 (`main.tex:719-733`): commit to bit vectors `aL, aR` and evaluate
`q(z)`. -/
@[expose] noncomputable def rangeProofPhase1 {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G), .verifier (Fˣ × F), .prover F (OracleInterface.full F)]
      G (Fin m → ℕ)
      ((RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) × IpaClaim F G (Nat.clog 2 m))
      ((IpaWit F (Nat.clog 2 (m * n))) × IpaWit F (Nat.clog 2 m)) where
  prover P vals :=
    let aL : Fin m × Fin n → F := aggBitVec vals
    let aR : Fin m × Fin n → F := aggBitComplement aL
    let v : Fin m → F := fun j => (vals j : F)
    let A := pedersenVecCommit (prm.gMN ∘ finToClog) (prm.hMN ∘ finToClog)
      (aL ∘ finProdFinEquiv.symm) (aR ∘ finProdFinEquiv.symm)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (G × ((Fˣ × F) → Cslib.ProbOracleComp Cslib.OracleSpec.empty _)) from
      pure (A, fun (y, z) =>
        let q := rangeQ z v
        let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
        let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
        let wit1 : IpaWit F (Nat.clog 2 m) := ⟨padPow2 0 v, padPow2 0 (zPowVec z)⟩
        let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G :=
          fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
        let t := rangeT n (y : F) z v
        let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
          (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
        let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
        let wit2 : IpaWit F (Nat.clog 2 (m * n)) :=
          ⟨padPow2 0 (rangeL aL z ∘ finProdFinEquiv.symm),
            padPow2 0 (rangeR aR (y : F) z ∘ finProdFinEquiv.symm)⟩
        pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty
            (F × (((RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) ×
              IpaClaim F G (Nat.clog 2 m)) ×
              (IpaWit F (Nat.clog 2 (m * n)) × IpaWit F (Nat.clog 2 m)))) from
          pure (q, (((⟨P, A, y, z, q⟩, claim2), claim1), (wit2, wit1))))))
  verifier :=
    { samplers := (Cslib.ProbComp.uniform (Fˣ × F), ())
      decide := fun P yz => do
        let A : G ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec
            [.prover G (OracleInterface.full G), .verifier (Fˣ × F),
              .prover F (OracleInterface.full F)])
          (.inr (.inl ()))
        let q : F ← Cslib.OracleComp.query
          (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec
            [.prover G (OracleInterface.full G), .verifier (Fˣ × F),
              .prover F (OracleInterface.full F)])
          (.inr (.inr (.inl ())))
        let y := yz.1.1
        let z := yz.1.2
        let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
        let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
        let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G :=
          fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
        let t := rangeDelta m n (y : F) z + z ^ 2 * q
        let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
          (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
        let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
        return some ((⟨P, A, y, z, q⟩, claim2), claim1) }

private theorem rangeHPrime_eq_pad {m n : ℕ} {F G : Type} [Field F] [AddCommGroup G] [Module F G]
    (h_mn : Fin (2 ^ Nat.clog 2 (m * n)) → G) (y : F) :
    (fun i => (y⁻¹) ^ i.val • h_mn i) ∘ finToClog ∘ finProdFinEquiv =
      rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) y :=
  rfl

private theorem rangeProofPhase1_complete {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) :
    (rangeProofPhase1 (F := F) prm).Complete World.plain
      (rangeProofInRel (n := n) (F := F) prm.gM)
      (fun ((_, claim2), claim1) (wit2, wit1) =>
        ipaRel (F := F) (Nat.clog 2 (m * n)) claim2 wit2 ∧
          ipaRel (F := F) (Nat.clog 2 m) claim1 wit1) 0 := by
  intro P vals ⟨hP, hvals⟩
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [rangeProofPhase1, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    _root_.PMF.pure_bind, _root_.PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
  refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun (y, z) => le_of_eq <|
    (PMF.toOuterMeasure_pure_apply _ _).trans <|
      ite_eq_right fun h => h ⟨?_, ?_, ?_⟩
  · rfl
  · let aL : Fin m × Fin n → F := aggBitVec vals
    let aR : Fin m × Fin n → F := aggBitComplement aL
    let g_idx := prm.gMN ∘ finToClog ∘ finProdFinEquiv
    let h_idx := prm.hMN ∘ finToClog ∘ finProdFinEquiv
    let A := pedersenVecCommit (prm.gMN ∘ finToClog) (prm.hMN ∘ finToClog)
      (aL ∘ finProdFinEquiv.symm) (aR ∘ finProdFinEquiv.symm)
    have hA_idx : A = pedersenVecCommit g_idx h_idx aL aR := by
      dsimp only [A, g_idx, h_idx]
      rw [pedersenVecCommit_def, pedersenVecCommit_def,
        ← vectorCommit_equiv finProdFinEquiv.symm g_idx aL,
        ← vectorCommit_equiv finProdFinEquiv.symm h_idx aR]
      congr 1 <;> congr 1 <;> funext i <;>
        exact congrArg (_ ∘ finToClog) (finProdFinEquiv.apply_symm_apply i).symm
    have hcomm := rangeProof_commit_eq g_idx h_idx A aL aR y.ne_zero z hA_idx
    have hinn := rangeProof_inner_eq (F := F) vals hvals (y : F) z
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [pedersenVecCommit_padPow2]
      refine hcomm.trans ?_
      rw [pedersenVecCommit_def, pedersenVecCommit_def,
        ← vectorCommit_equiv finProdFinEquiv.symm g_idx (rangeL aL z),
        ← vectorCommit_equiv finProdFinEquiv.symm (rangeHPrime h_idx (y : F)) (rangeR aR (y : F) z)]
      congr 1
      · congr 1; funext i
        exact congrArg (prm.gMN ∘ finToClog) (finProdFinEquiv.apply_symm_apply i)
      · congr 1; funext i
        have hi : finProdFinEquiv (finProdFinEquiv.symm i) = i := finProdFinEquiv.apply_symm_apply i
        dsimp only [Function.comp_apply]
        rw [rangeHPrime_apply]
        dsimp only [h_idx, Function.comp_apply]
        rw [hi, finToClog_val]
    · dsimp only at hinn ⊢
      rw [← hinn, vecInner_padPow2, vecInner_equiv]
  · refine ⟨?_, ?_⟩
    · dsimp only
      rw [pedersenVecCommit_padPow2, pedersenVecCommit_def, hP]
    · dsimp only
      rw [rangeQ_def, vecInner_padPow2, vecInner_def, vecInner_def]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **Algorithm 6 (`main.tex:719-746`)** as a composed
`Cslib.Interactive.Reduction` in the plain model. -/
@[expose] noncomputable def rangeProofReduction {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (rangeProofSpec F G m n)
      G (Fin m → ℕ) Unit Unit :=
  ((rangeProofPhase1 prm).append
    (Reduction.frame
      (Ctx := RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n)))
      (WCtx := IpaWit F (Nat.clog 2 (m * n)))
      (ipaReduction (F := F) (G := G) (Nat.clog 2 m)))).append
    ((pureCheckReduction (fun x => x.1.2) (fun w => w.1) (fun _ => true)).append
      (ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n))))

/-- **Completeness of `rangeProofReduction` (`Algorithm 6`, `main.tex:719-746`)**:
honest executions accept with error `0`. -/
theorem rangeProofReduction_complete {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G) :
    (rangeProofReduction (F := F) (G := G) prm).Complete World.plain
      (rangeProofInRel (n := n) (F := F) prm.gM) Accept 0 := by
  have h1 := rangeProofPhase1_complete (F := F) prm
  have h2 := Reduction.Complete.frame
    (fun (p : RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n)))
         (w : IpaWit F (Nat.clog 2 (m * n))) =>
      ipaRel (Nat.clog 2 (m * n)) p.2 w)
    (ipaReduction_complete (F := F) (G := G) (Nat.clog 2 m))
  have h12 := h1.append h2
  have hchk :
      (pureCheckReduction
        (S₁ := (RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) × Unit)
        (W₁ := IpaWit F (Nat.clog 2 (m * n)) × Unit)
        (fun x => x.1.2) (fun w => w.1) (fun _ => true)).Complete World.plain
        (fun x w => ipaRel (Nat.clog 2 (m * n)) x.1.2 w.1 ∧ Accept x.2 w.2)
        (ipaRel (Nat.clog 2 (m * n))) 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h.1⟩
  have h3 := hchk.append (ipaReduction_complete (F := F) (G := G) (Nat.clog 2 (m * n)))
  have hall := h12.append h3
  dsimp only [rangeProofReduction]
  simpa only [zero_add] using hall

/-- Embedded IPA cheating event for Algorithm 6 relative to a committed value vector
`v : Fin m → F` (`P = g_m^v`): either `IPA₁` accepts a false inner product `q ≠ ⟨z^m, v⟩`,
or `IPA₂` accepts `(P'', t)` even though no commitment opening `(aL, aR)` of `A` satisfies
`t = ⟨rangeFullL aL z, rangeFullR aR y z⟩`. -/
@[expose] def RangeProofIpaCheats {m n : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P : G) (v : Fin m → F) (τ : Spec.Transcript (rangeProofSpec F G m n)) : Prop :=
  let sp := Spec.Transcript.split
    ([.prover G (OracleInterface.full G), .verifier (Fˣ × F),
        .prover F (OracleInterface.full F)] ++
      ipaSpec F G (Nat.clog 2 m))
    ([] ++ ipaSpec F G (Nat.clog 2 (m * n))) τ
  let sp1 := Spec.Transcript.split
    [.prover G (OracleInterface.full G), .verifier (Fˣ × F), .prover F (OracleInterface.full F)]
    (ipaSpec F G (Nat.clog 2 m)) sp.1
  let A := sp1.1.1
  let y := sp1.1.2.1.1
  let z := sp1.1.2.1.2
  let q := sp1.1.2.2.1
  let τ₁ := sp1.2
  let τ₂ := sp.2
  let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
  let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
  let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G := fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
  let t := rangeDelta m n (y : F) z + z ^ 2 * q
  let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
    (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
  let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
  ((ipaReduction (F := F) (G := G) (Nat.clog 2 m)).verifier.outputOn claim1 τ₁ = some () ∧
      q ≠ rangeQ z v) ∨
  ((ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n))).verifier.outputOn claim2 τ₂ = some () ∧
    ∀ aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F,
      A = pedersenVecCommit prm.gMN prm.hMN aL aR →
      t ≠ vecInner (rangeFullL aL z) (rangeFullR aR (y : F) z))

/-- Explicit tuple witnessing a discrete-logarithm relation in either `(gM, hM, u)` or
`(gMN, hMN, u)` of `RangeProofParams`. -/
inductive RangeProofDLogRelTuple (m n : ℕ) (F : Type) : Type where
  /-- Relation in the `m`-coordinate generators `(gM, hM, u)`. -/
  | mRel : DLogRelTuple (Fin (2 ^ Nat.clog 2 m)) F → RangeProofDLogRelTuple m n F
  /-- Relation in the `(m * n)`-coordinate generators `(gMN, hMN, u)`. -/
  | mnRel : DLogRelTuple (Fin (2 ^ Nat.clog 2 (m * n))) F → RangeProofDLogRelTuple m n F

/-- Validity of a `RangeProofDLogRelTuple` with respect to `prm : RangeProofParams m n G`. -/
@[expose] def RangeProofDLogRelTuple.Valid {m n : ℕ} {F G : Type} [Field F] [AddCommGroup G]
    [Module F G] (prm : RangeProofParams m n G) : RangeProofDLogRelTuple m n F → Prop
  | .mRel rel => rel.Valid prm.gM prm.hM prm.u
  | .mnRel rel => rel.Valid prm.gMN prm.hMN prm.u

/-- Construct a concrete `Spec.Transcript (rangeProofSpec F G m n)` from `(A, y, z, q, τ₁, τ₂)`. -/
@[expose] def mkRangeProofTranscript {m n : ℕ} {F G : Type} [Monoid F]
    (A : G) (y : Fˣ) (z q : F)
    (τ₁ : Spec.Transcript (ipaSpec F G (Nat.clog 2 m)))
    (τ₂ : Spec.Transcript (ipaSpec F G (Nat.clog 2 (m * n)))) :
    Spec.Transcript (rangeProofSpec F G m n) :=
  Spec.Transcript.append
    ([.prover G (OracleInterface.full G), .verifier (Fˣ × F), .prover F (OracleInterface.full F)] ++
      ipaSpec F G (Nat.clog 2 m))
    ([] ++ ipaSpec F G (Nat.clog 2 (m * n)))
    (Spec.Transcript.append
      [.prover G (OracleInterface.full G), .verifier (Fˣ × F), .prover F (OracleInterface.full F)]
      (ipaSpec F G (Nat.clog 2 m)) (A, (y, z), q, ()) τ₁)
    τ₂

/-- Exact `plainLaw` decomposition of `rangeProofPhase1`. -/
theorem rangeProofPhase1_plainLaw {m n : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    {α : Type} (P_strat : Cslib.ProbOracleComp Cslib.OracleSpec.empty
      (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
        (rangeProofSpec F G m n) α)) :
    plainLaw ((ProverStrategy.split _ (ipaSpec F G (Nat.clog 2 m)) ·) <$>
      ((ProverStrategy.split _ ([] ++ ipaSpec F G (Nat.clog 2 (m * n))) ·) <$> P_strat) >>=
        runStrategy _ (rangeProofPhase1 (F := F) prm).verifier.samplers) =
      (plainLaw P_strat).bind fun st0 =>
        (plainLaw (ProverStrategy.split
            [.prover G (OracleInterface.full G), .verifier (Fˣ × F),
              .prover F (OracleInterface.full F)]
            (ipaSpec F G (Nat.clog 2 m))
            (ProverStrategy.split _ ([] ++ ipaSpec F G (Nat.clog 2 (m * n))) st0))).bind
          fun (A, k1) =>
            (Cslib.Probability.PMF.uniformOfFintype (Fˣ × F)).bind fun yz =>
              (plainLaw (k1 yz)).bind fun st2 =>
                (plainLaw st2).bind fun (q, k2) =>
                  PMF.pure ((A, yz, q, ()), k2) := by
  simp only [rangeProofPhase1, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    plainLaw_map, _root_.PMF.pure_bind, _root_.PMF.bind_map, _root_.PMF.bind_bind,
    Cslib.ProbComp.eval_uniform]
  rfl

/-- Appending the three stages of `rangeProofReduction` yields `mkRangeProofTranscript`. -/
theorem rangeProofReduction_outputOn_mk {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P A : G) (y : Fˣ) (z q : F)
    (τ₁ : Spec.Transcript (ipaSpec F G (Nat.clog 2 m)))
    (τ₂ : Spec.Transcript (ipaSpec F G (Nat.clog 2 (m * n)))) :
    (((rangeProofPhase1 (F := F) prm).verifier.append
        (Reduction.frame
          (Ctx := RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n)))
          (WCtx := IpaWit F (Nat.clog 2 (m * n)))
          (ipaReduction (F := F) (G := G) (Nat.clog 2 m))).verifier).append
        ((pureCheckReduction
          (fun (x : (RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) × Unit) => x.1.2)
          (fun (w : IpaWit F (Nat.clog 2 (m * n)) × Unit) => w.1) (fun _ => true)).append
          (ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n)))).verifier).outputOn
      P (Spec.Transcript.append _ ([] ++ ipaSpec F G (Nat.clog 2 (m * n)))
          (Spec.Transcript.append _ (ipaSpec F G (Nat.clog 2 m)) (A, (y, z), q, ()) τ₁) τ₂) =
    (rangeProofReduction (F := F) prm).verifier.outputOn P
      (mkRangeProofTranscript A y z q τ₁ τ₂) :=
  rfl

/-- Explicit unfolding of `RangeProofIpaCheats` on `mkRangeProofTranscript`. -/
theorem rangeProofIpaCheats_mk_iff {m n : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P A : G) (y : Fˣ) (z q : F)
    (v : Fin m → F)
    (τ₁ : Spec.Transcript (ipaSpec F G (Nat.clog 2 m)))
    (τ₂ : Spec.Transcript (ipaSpec F G (Nat.clog 2 (m * n)))) :
    RangeProofIpaCheats prm P v (mkRangeProofTranscript A y z q τ₁ τ₂) ↔
      let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
      let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
      let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G := fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
      let t := rangeDelta m n (y : F) z + z ^ 2 * q
      let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
        (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
      let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
      ((ipaReduction (F := F) (G := G) (Nat.clog 2 m)).verifier.outputOn claim1 τ₁ = some () ∧
          q ≠ rangeQ z v) ∨
      ((ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n))).verifier.outputOn claim2 τ₂ =
          some () ∧
        ∀ aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F,
          A = pedersenVecCommit prm.gMN prm.hMN aL aR →
          t ≠ vecInner (rangeFullL aL z) (rangeFullR aR (y : F) z)) := by
  simp only [RangeProofIpaCheats, mkRangeProofTranscript, Spec.Transcript.split_append]

/-- Accepting output characterization for `rangeProofReduction` on `mkRangeProofTranscript`. -/
theorem rangeProof_outputOn_split {m n : ℕ} {F G : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P A : G) (y : Fˣ) (z q : F)
    (τ₁ : Spec.Transcript (ipaSpec F G (Nat.clog 2 m)))
    (τ₂ : Spec.Transcript (ipaSpec F G (Nat.clog 2 (m * n))))
    (hout : (rangeProofReduction (F := F) prm).verifier.outputOn P
      (mkRangeProofTranscript A y z q τ₁ τ₂) = some ()) :
    let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
    let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
    let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G := fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
    let t := rangeDelta m n (y : F) z + z ^ 2 * q
    let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
      (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
    let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
    (ipaReduction (F := F) (G := G) (Nat.clog 2 m)).verifier.outputOn claim1 τ₁ = some () ∧
    (ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n))).verifier.outputOn
      claim2 τ₂ = some () := by
  dsimp only [mkRangeProofTranscript, rangeProofReduction, Reduction.append] at hout
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hout
  obtain ⟨mid, hmid, hright⟩ := hout
  rw [outputOn_append, Spec.Transcript.split_append, Option.bind_eq_some_iff] at hmid
  obtain ⟨mid1, hmid1, hmid2⟩ := hmid
  have hphase1 :
      (rangeProofPhase1 (F := F) prm).verifier.outputOn P (A, (y, z), q, ()) =
        some ((⟨P, A, y, z, q⟩,
          ⟨prm.gMN, fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i, prm.u,
            rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
              (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z,
            rangeDelta m n (y : F) z + z ^ 2 * q⟩),
          ⟨prm.gM, prm.hM, prm.u, P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z), q⟩) := rfl
  rw [hphase1, Option.some.injEq] at hmid1
  subst hmid1
  rw [Verifier.outputOn_frame] at hmid2
  obtain ⟨u1, hipa1, hmid2_eq⟩ := Option.map_eq_some_iff.mp hmid2
  cases u1
  subst hmid2_eq
  rw [outputOn_append, Option.bind_eq_some_iff] at hright
  obtain ⟨c2, hc2, hipa2⟩ := hright
  rw [Verifier.outputOn_pureCheckReduction] at hc2
  simp only [ite_true, Option.some.injEq] at hc2
  subst hc2
  exact ⟨hipa1, hipa2⟩

private theorem rangeProof_full_commit_eq {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] (g_mn h_mn : Fin (2 ^ Nat.clog 2 (m * n)) → G) (A : G)
    (aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F) {y : F} (hy : y ≠ 0) (z : F)
    (hA : A = pedersenVecCommit g_mn h_mn aL aR) :
    rangePPrime A (g_mn ∘ finToClog ∘ finProdFinEquiv) (h_mn ∘ finToClog ∘ finProdFinEquiv) y z =
      pedersenVecCommit g_mn (fun i => (y⁻¹) ^ i.val • h_mn i)
        (rangeFullL aL z) (rangeFullR aR y z) := by
  let g_idx := g_mn ∘ finToClog ∘ finProdFinEquiv
  let h_idx := h_mn ∘ finToClog ∘ finProdFinEquiv
  let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G := fun i => (y⁻¹) ^ i.val • h_mn i
  let S_lt := Finset.univ.filter (fun i : Fin (2 ^ Nat.clog 2 (m * n)) => i.val < m * n)
  have hlt_bij :
      ∀ (t : Fin (2 ^ Nat.clog 2 (m * n)) → G) (f : Fin m × Fin n → G),
        (∀ k : Fin m × Fin n, f k = t (finToClog (finProdFinEquiv k))) →
        (∑ k : Fin m × Fin n, f k) =
          ∑ i : Fin (2 ^ Nat.clog 2 (m * n)), if i.val < m * n then t i else 0 := by
    intro t f hf
    have hbij : (∑ k : Fin m × Fin n, f k) = ∑ i ∈ S_lt, t i := by
      refine Finset.sum_bij (fun k _ => finToClog (finProdFinEquiv k))
        (fun k _ => by simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and,
          finToClog_val]; exact (finProdFinEquiv k).isLt)
        (fun k₁ _ k₂ _ heq => finProdFinEquiv.injective (Fin.ext (by
          simpa only [finToClog_val] using congrArg Fin.val heq)))
        (fun i hi => by
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨finProdFinEquiv.symm ⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext ?_⟩
          change (finProdFinEquiv (finProdFinEquiv.symm ⟨i.val, hi⟩)).val = i.val
          rw [Equiv.apply_symm_apply])
        (fun k _ => hf k)
    rw [hbij, Finset.sum_filter]
  have hgl : vectorCommit g_mn aL + vectorCommit g_idx (fun _ => -z) =
      vectorCommit g_mn (rangeFullL aL z) := by
    have hneg : vectorCommit g_idx (fun _ => -z) =
        ∑ i : Fin (2 ^ Nat.clog 2 (m * n)), (if i.val < m * n then -z else 0) • g_mn i := by
      rw [vectorCommit_def]
      dsimp only [g_idx, Function.comp_apply]
      rw [hlt_bij (fun i => (-z) • g_mn i) _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [vectorCommit_def, hneg, ← Finset.sum_add_distrib, vectorCommit_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [rangeFullL]; split_ifs <;> simp [sub_eq_add_neg, add_smul]
  have hhr :
      vectorCommit h_mn aR + vectorCommit (rangeHPrime h_idx y) (fun k => z * yPowVec y k) +
        ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) • rangeHPrime h_idx y (j, b) =
      vectorCommit h' (rangeFullR aR y z) := by
    have h1' : vectorCommit (rangeHPrime h_idx y) (fun k => z * yPowVec y k) =
        ∑ i : Fin (2 ^ Nat.clog 2 (m * n)), (if i.val < m * n then z else 0) • h_mn i := by
      rw [vectorCommit_def, hlt_bij (fun i => z • h_mn i) _ (fun k => by
        rw [rangeHPrime_apply, smul_smul, yPowVec_apply, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hy, one_pow, mul_one]; rfl)]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    let term : Fin (2 ^ Nat.clog 2 (m * n)) → G := fun i =>
      if h : i.val < m * n then
        let jb := finProdFinEquiv.symm ⟨i.val, h⟩
        (z ^ (jb.1.val + 2) * (2 : F) ^ jb.2.val * (y⁻¹) ^ i.val) • h_mn i
      else 0
    have h2 : (∑ j : Fin m, ∑ b : Fin n,
          (z ^ (j.val + 2) * (2 : F) ^ b.val) • rangeHPrime h_idx y (j, b)) =
        ∑ i : Fin (2 ^ Nat.clog 2 (m * n)), term i := by
      rw [← Fintype.sum_prod_type (fun k : Fin m × Fin n =>
        (z ^ (k.1.val + 2) * (2 : F) ^ k.2.val) • rangeHPrime h_idx y k)]
      rw [hlt_bij term _ (fun k => by
        have hk : (finToClog (finProdFinEquiv k)).val < m * n := by
          rw [finToClog_val]; exact (finProdFinEquiv k).isLt
        have hidx : finProdFinEquiv.symm ⟨(finToClog (finProdFinEquiv k)).val, hk⟩ = k := by
          have : (⟨(finToClog (finProdFinEquiv k)).val, hk⟩ : Fin (m * n)) =
              finProdFinEquiv k := Fin.ext (by rw [finToClog_val])
          rw [this, Equiv.symm_apply_apply]
        dsimp only [term]
        rw [dite_eq_left_of_eq_true (eq_true hk), hidx, rangeHPrime_apply, smul_smul,
          finToClog_val]; rfl)]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [term]; split_ifs <;> rfl
    rw [vectorCommit_def, h1', h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      vectorCommit_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [h', term, rangeFullR]
    have hyi : y ^ i.val * (y⁻¹) ^ i.val = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hy, one_pow]
    by_cases hi : i.val < m * n
    · simp only [hi, ↓reduceDIte, ↓reduceIte, smul_smul, ← add_smul]
      congr 1
      calc aR i + z + z ^ ((finProdFinEquiv.symm ⟨i.val, hi⟩).1.val + 2) *
            (2 : F) ^ (finProdFinEquiv.symm ⟨i.val, hi⟩).2.val * (y⁻¹) ^ i.val
          = (aR i + z) * (y ^ i.val * (y⁻¹) ^ i.val) +
            z ^ ((finProdFinEquiv.symm ⟨i.val, hi⟩).1.val + 2) *
              (2 : F) ^ (finProdFinEquiv.symm ⟨i.val, hi⟩).2.val * (y⁻¹) ^ i.val := by
            rw [hyi, mul_one]
        _ = _ := by ring
    · simp only [hi, ↓reduceDIte, ↓reduceIte, zero_smul, add_zero, smul_smul]
      congr 1
      calc aR i = aR i * (y ^ i.val * (y⁻¹) ^ i.val) := by rw [hyi, mul_one]
        _ = _ := by ring
  change A + vectorCommit g_idx (fun _ => -z) +
      vectorCommit (rangeHPrime h_idx y) (fun k => z * yPowVec y k) +
      ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) •
        rangeHPrime h_idx y (j, b) = _
  rw [hA, pedersenVecCommit_def, pedersenVecCommit_def, ← hgl, ← hhr]
  abel

/-- Left-vector lift from `(ℓ, z)` to `aL` in `rangeProof_lift_aL_aR`. -/
@[expose] def rangeLiftAL {m n : ℕ} {F : Type*} [Ring F]
    (ℓ : Fin (2 ^ Nat.clog 2 (m * n)) → F) (z : F) :
    Fin (2 ^ Nat.clog 2 (m * n)) → F :=
  fun i => if i.val < m * n then ℓ i + z else ℓ i

/-- Right-vector lift from `(r, y, z)` to `aR` in `rangeProof_lift_aL_aR`. -/
@[expose] def rangeLiftAR (m n : ℕ) {F : Type*} [Field F]
    (r : Fin (2 ^ Nat.clog 2 (m * n)) → F) (y z : F) :
    Fin (2 ^ Nat.clog 2 (m * n)) → F :=
  fun i =>
    if h : i.val < m * n then
      let jb := finProdFinEquiv.symm ⟨i.val, h⟩
      (y⁻¹) ^ i.val * (r i - z ^ (jb.1.val + 2) * (2 : F) ^ jb.2.val) - z
    else (y⁻¹) ^ i.val * r i

theorem rangeProof_lift_aL_aR_eq {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] (g_mn h_mn : Fin (2 ^ Nat.clog 2 (m * n)) → G) (A : G)
    (y : Fˣ) (z : F) (ℓ r : Fin (2 ^ Nat.clog 2 (m * n)) → F)
    (hP'' : rangePPrime A (g_mn ∘ finToClog ∘ finProdFinEquiv)
        (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F) z =
      pedersenVecCommit g_mn (fun i => ((y : F)⁻¹) ^ i.val • h_mn i) ℓ r) :
    A = pedersenVecCommit g_mn h_mn (rangeLiftAL ℓ z) (rangeLiftAR m n r (y : F) z) ∧
      rangeFullL (rangeLiftAL ℓ z) z = ℓ ∧
      rangeFullR (rangeLiftAR m n r (y : F) z) (y : F) z = r := by
  let aL := rangeLiftAL ℓ z
  let aR := rangeLiftAR m n r (y : F) z
  have hL : rangeFullL aL z = ℓ := by
    funext i
    dsimp only [rangeFullL, aL, rangeLiftAL]
    split_ifs <;> ring
  have hR : rangeFullR aR (y : F) z = r := by
    funext i
    have hyi : (y : F) ^ i.val * ((y : F)⁻¹) ^ i.val = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ y.ne_zero, one_pow]
    dsimp only [rangeFullR, aR, rangeLiftAR]
    split_ifs with h
    · calc
        (y : F) ^ i.val * (((y : F)⁻¹) ^ i.val * (r i -
            z ^ ((finProdFinEquiv.symm ⟨i.val, h⟩).1.val + 2) *
              (2 : F) ^ (finProdFinEquiv.symm ⟨i.val, h⟩).2.val) - z + z) +
            z ^ ((finProdFinEquiv.symm ⟨i.val, h⟩).1.val + 2) *
              (2 : F) ^ (finProdFinEquiv.symm ⟨i.val, h⟩).2.val
            = ((y : F) ^ i.val * ((y : F)⁻¹) ^ i.val) * (r i -
                z ^ ((finProdFinEquiv.symm ⟨i.val, h⟩).1.val + 2) *
                  (2 : F) ^ (finProdFinEquiv.symm ⟨i.val, h⟩).2.val) +
              z ^ ((finProdFinEquiv.symm ⟨i.val, h⟩).1.val + 2) *
                (2 : F) ^ (finProdFinEquiv.symm ⟨i.val, h⟩).2.val := by ring
        _ = r i := by rw [hyi, one_mul]; ring
    · calc
        (y : F) ^ i.val * (((y : F)⁻¹) ^ i.val * r i) =
            ((y : F) ^ i.val * ((y : F)⁻¹) ^ i.val) * r i := by ring
        _ = r i := by rw [hyi, one_mul]
  have hfull := rangeProof_full_commit_eq g_mn h_mn (pedersenVecCommit g_mn h_mn aL aR)
    aL aR y.ne_zero z rfl
  rw [hL, hR, ← hP''] at hfull
  change pedersenVecCommit g_mn h_mn aL aR +
      vectorCommit (g_mn ∘ finToClog ∘ finProdFinEquiv) (fun _ => -z) +
      vectorCommit (rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F))
        (fun k => z * yPowVec (y : F) k) +
      ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) •
        rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F) (j, b) =
    A + vectorCommit (g_mn ∘ finToClog ∘ finProdFinEquiv) (fun _ => -z) +
      vectorCommit (rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F))
        (fun k => z * yPowVec (y : F) k) +
      ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) •
        rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F) (j, b) at hfull
  have hcancel : pedersenVecCommit g_mn h_mn aL aR = A := by
    apply add_right_cancel (b := vectorCommit (g_mn ∘ finToClog ∘ finProdFinEquiv) (fun _ => -z) +
      vectorCommit (rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F))
        (fun k => z * yPowVec (y : F) k) +
      ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) •
        rangeHPrime (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F) (j, b))
    simpa only [add_assoc] using hfull
  exact ⟨hcancel.symm, hL, hR⟩

theorem rangeProof_lift_aL_aR {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G]
    [Module F G] (g_mn h_mn : Fin (2 ^ Nat.clog 2 (m * n)) → G) (A : G)
    (y : Fˣ) (z : F) (ℓ r : Fin (2 ^ Nat.clog 2 (m * n)) → F)
    (hP'' : rangePPrime A (g_mn ∘ finToClog ∘ finProdFinEquiv)
        (h_mn ∘ finToClog ∘ finProdFinEquiv) (y : F) z =
      pedersenVecCommit g_mn (fun i => ((y : F)⁻¹) ^ i.val • h_mn i) ℓ r) :
    ∃ aL aR : Fin (2 ^ Nat.clog 2 (m * n)) → F,
      A = pedersenVecCommit g_mn h_mn aL aR ∧
      rangeFullL aL z = ℓ ∧ rangeFullR aR (y : F) z = r :=
  ⟨rangeLiftAL ℓ z, rangeLiftAR m n r (y : F) z,
    rangeProof_lift_aL_aR_eq g_mn h_mn A y z ℓ r hP''⟩

/-- Tree of accepting transcripts for Algorithm 6 (`rangeProofReduction`) over a
`(2 ^ Nat.clog 2 (m * n)) × (m + 2)` challenge grid `(ys, zs)`, holding a `2 × 4^(clog 2 m)`
tree for `IPA₁` and a `2 × 4^(clog 2 (m*n))` tree for `IPA₂` at each `(iy, iz)`. -/
structure RangeProofTranscriptTree (m n : ℕ) (F G : Type) [Monoid F] where
  /-- Prover's initial bit-commitment `A`. -/
  A : G
  /-- Distinct nonzero challenges `y ∈ Fˣ` along the first axis. -/
  ys : Fin (2 ^ Nat.clog 2 (m * n)) → Fˣ
  /-- Distinct challenges `z ∈ F` along the second axis. -/
  zs : Fin (m + 2) → F
  /-- At each `(iy, iz)`: claimed `q(z)` plus the two IPA transcript trees. -/
  node : Fin (2 ^ Nat.clog 2 (m * n)) → Fin (m + 2) →
    F × IpaTranscriptTree F G (Nat.clog 2 m) × IpaTranscriptTree F G (Nat.clog 2 (m * n))

/-- Challenge validity predicate for `RangeProofTranscriptTree`. -/
@[expose] def RangeProofTranscriptTree.ValidChallenges {m n : ℕ} {F G : Type} [Monoid F]
    (tr : RangeProofTranscriptTree m n F G) : Prop :=
  Function.Injective tr.ys ∧ Function.Injective tr.zs ∧
    ∀ iy iz, (tr.node iy iz).2.1.ValidChallenges ∧ (tr.node iy iz).2.2.ValidChallenges

/-- Concrete `Spec.Transcript (rangeProofSpec F G m n)` at leaf `(iy, iz, s₁, p₁, s₂, p₂)`. -/
@[expose] def RangeProofTranscriptTree.transcriptAt {m n : ℕ} {F G : Type} [Monoid F]
    (tr : RangeProofTranscriptTree m n F G)
    (iy : Fin (2 ^ Nat.clog 2 (m * n))) (iz : Fin (m + 2))
    (s₁ : Bool) (p₁ : Fin (Nat.clog 2 m) → Fin 4)
    (s₂ : Bool) (p₂ : Fin (Nat.clog 2 (m * n)) → Fin 4) :
    Spec.Transcript (rangeProofSpec F G m n) :=
  mkRangeProofTranscript tr.A (tr.ys iy) (tr.zs iz) (tr.node iy iz).1
    ((tr.node iy iz).2.1.transcriptAt s₁ p₁) ((tr.node iy iz).2.2.transcriptAt s₂ p₂)

/-- Unfolding equation for `RangeProofTranscriptTree.transcriptAt`. -/
theorem RangeProofTranscriptTree.transcriptAt_def {m n : ℕ} {F G : Type} [Monoid F]
    (tr : RangeProofTranscriptTree m n F G) iy iz s₁ p₁ s₂ p₂ :
    tr.transcriptAt iy iz s₁ p₁ s₂ p₂ = mkRangeProofTranscript tr.A (tr.ys iy) (tr.zs iz)
      (tr.node iy iz).1 ((tr.node iy iz).2.1.transcriptAt s₁ p₁)
      ((tr.node iy iz).2.2.transcriptAt s₂ p₂) := rfl

/-- Computably extract `(aL, aR)` or a `RangeProofDLogRelTuple` at a single grid point
`(iy, iz)` of `RangeProofTranscriptTree`. -/
@[expose] def rangeProofPointExtract {m n : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (v : Fin m → F) (tr : RangeProofTranscriptTree m n F G)
    (iy : Fin (2 ^ Nat.clog 2 (m * n))) (iz : Fin (m + 2)) :
    Sum ((Fin (2 ^ Nat.clog 2 (m * n)) → F) × (Fin (2 ^ Nat.clog 2 (m * n)) → F))
      (RangeProofDLogRelTuple m n F) :=
  let q := (tr.node iy iz).1
  let y := tr.ys iy
  let z := tr.zs iz
  match ipaReductionExtract q (tr.node iy iz).2.1 with
  | Sum.inr rel₁ => Sum.inr (.mRel rel₁)
  | Sum.inl (a₁, b₁) =>
    if finFunNe a₁ (padPow2 0 v) || finFunNe b₁ (padPow2 0 (zPowVec z)) then
      Sum.inr (.mRel ⟨a₁ - padPow2 0 v, b₁ - padPow2 0 (zPowVec z), 0⟩)
    else
      match ipaReductionExtract (rangeDelta m n (y : F) z + z ^ 2 * q) (tr.node iy iz).2.2 with
      | Sum.inr rel₂ => Sum.inr (.mnRel (rel₂.scaleH (fun i => ((y : F)⁻¹) ^ i.val)))
      | Sum.inl (ℓ, r) => Sum.inl (rangeLiftAL ℓ z, rangeLiftAR m n r (y : F) z)

private theorem rangeProofPoint_extract {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P : G) (v : Fin m → F) (hP : P = vectorCommit (prm.gM ∘ finToClog) v)
    (tr : RangeProofTranscriptTree m n F G) (hval : tr.ValidChallenges)
    (hacc : ∀ iy iz s₁ p₁ s₂ p₂,
      (rangeProofReduction (F := F) prm).verifier.outputOn P
        (tr.transcriptAt iy iz s₁ p₁ s₂ p₂) = some ())
    (iy : Fin (2 ^ Nat.clog 2 (m * n))) (iz : Fin (m + 2)) :
    match rangeProofPointExtract v tr iy iz with
    | Sum.inl (aL, aR) =>
      tr.A = pedersenVecCommit prm.gMN prm.hMN aL aR ∧
      MvPolynomial.eval ![(tr.ys iy : F), tr.zs iz] (rangeErrorPolyFull aL aR v) = 0
    | Sum.inr rel => rel.Valid prm := by
  let q := (tr.node iy iz).1
  let y := tr.ys iy
  let z := tr.zs iz
  have hsplit : ∀ s₁ p₁ s₂ p₂,
      (ipaReduction (F := F) (G := G) (Nat.clog 2 m)).verifier.outputOn
        ⟨prm.gM, prm.hM, prm.u, P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z), q⟩
        ((tr.node iy iz).2.1.transcriptAt s₁ p₁) = some () ∧
      (ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n))).verifier.outputOn
        ⟨prm.gMN, fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i, prm.u,
          rangePPrime tr.A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
            (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z,
          rangeDelta m n (y : F) z + z ^ 2 * q⟩
        ((tr.node iy iz).2.2.transcriptAt s₂ p₂) = some () :=
    fun s₁ p₁ s₂ p₂ =>
      rangeProof_outputOn_split prm P tr.A y z q _ _ (hacc iy iz s₁ p₁ s₂ p₂)
  have hipa1 := ipaReduction_tree_extract
    ⟨prm.gM, prm.hM, prm.u, P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z), q⟩
    (tr.node iy iz).2.1 (hval.2.2 iy iz).1
    (fun s₁ p₁ => (hsplit s₁ p₁ false (fun _ => 0)).1)
  have hipa2 := ipaReduction_tree_extract
    ⟨prm.gMN, fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i, prm.u,
      rangePPrime tr.A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
        (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z,
      rangeDelta m n (y : F) z + z ^ 2 * q⟩
    (tr.node iy iz).2.2 (hval.2.2 iy iz).2
    (fun s₂ p₂ => (hsplit false (fun _ => 0) s₂ p₂).2)
  dsimp only [rangeProofPointExtract]
  cases hres1 : ipaReductionExtract q (tr.node iy iz).2.1 with
  | inr rel₁ => dsimp only at hipa1 ⊢; rw [hres1] at hipa1; exact hipa1
  | inl ab₁ =>
    obtain ⟨a₁, b₁⟩ := ab₁
    dsimp only at hipa1 ⊢; rw [hres1] at hipa1
    have hPhon : P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z) =
        pedersenVecCommit prm.gM prm.hM (padPow2 0 v) (padPow2 0 (zPowVec z)) := by
      rw [pedersenVecCommit_padPow2, pedersenVecCommit_def, hP]
    split_ifs with hne
    · have hne1 : a₁ ≠ padPow2 0 v ∨ b₁ ≠ padPow2 0 (zPowVec z) ∨ (0 : F) ≠ 0 := by
        simp only [Bool.or_eq_true, finFunNe_eq_true_iff] at hne
        exact hne.elim Or.inl (fun h => Or.inr (Or.inl h))
      have hcomm1 : pedersenVecCommit prm.gM prm.hM a₁ b₁ + (0 : F) • prm.u =
          pedersenVecCommit prm.gM prm.hM (padPow2 0 v) (padPow2 0 (zPowVec z)) +
            (0 : F) • prm.u := by
        rw [zero_smul, add_zero, add_zero, ← hipa1.1, hPhon]
      simpa only [RangeProofDLogRelTuple.Valid, DLogRelTuple.valid_iff, sub_zero] using
        pedersenVecCommit_eq_implies_dlogRel prm.gM prm.hM prm.u hne1 hcomm1
    · have hfalse : (finFunNe a₁ (padPow2 0 v) || finFunNe b₁ (padPow2 0 (zPowVec z))) = false :=
        Bool.eq_false_iff.mpr hne
      simp only [Bool.or_eq_false_iff, finFunNe_eq_false_iff] at hfalse
      have hq_eq : q = rangeQ z v := by
        have hq1 := hipa1.2
        rw [hq1, hfalse.1, hfalse.2, vecInner_padPow2, rangeQ_def, vecInner_def, vecInner_def]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      cases hres2 : ipaReductionExtract (rangeDelta m n (y : F) z + z ^ 2 * q)
          (tr.node iy iz).2.2 with
      | inr rel₂ =>
        dsimp only at hipa2 ⊢; rw [hres2] at hipa2
        exact DLogRelTuple.Valid_scaleH (fun i => pow_ne_zero _ (inv_ne_zero y.ne_zero)) hipa2
      | inl lr =>
        obtain ⟨ℓ, r⟩ := lr
        dsimp only at hipa2 ⊢; rw [hres2] at hipa2
        obtain ⟨hA_eq, hL_eq, hR_eq⟩ :=
          rangeProof_lift_aL_aR_eq prm.gMN prm.hMN tr.A y z ℓ r hipa2.1
        refine ⟨hA_eq, ?_⟩
        rw [eval_rangeErrorPolyFull, hL_eq, hR_eq, ← hipa2.2, hq_eq, ← rangeT_def, sub_self]

/-- Computable `Type`-level extractor for `rangeProofReduction` (Algorithm 6, `main.tex:719-746`):
operates strictly on transcript field elements over `[Field F] [DecidableEq F]` and returns either
`none` (certifying `v j ∈ [0, 2^n)` for every `j`) or `some rel` with an explicit
`RangeProofDLogRelTuple`. -/
@[expose] def rangeProofExtract {m n : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (v : Fin m → F) (tr : RangeProofTranscriptTree m n F G) :
    Option (RangeProofDLogRelTuple m n F) :=
  let iy₀ : Fin (2 ^ Nat.clog 2 (m * n)) := ⟨0, Nat.pow_pos (by decide)⟩
  let iz₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  match rangeProofPointExtract v tr iy₀ iz₀ with
  | Sum.inr rel₀ => some rel₀
  | Sum.inl (aL₀, aR₀) =>
    findSomeFin fun iy : Fin (2 ^ Nat.clog 2 (m * n)) =>
      findSomeFin fun iz : Fin (m + 2) =>
        match rangeProofPointExtract v tr iy iz with
        | Sum.inr rel => some rel
        | Sum.inl (aL, aR) =>
          if finFunNe aL aL₀ || finFunNe aR aR₀ then
            some (.mnRel ⟨aL - aL₀, aR - aR₀, 0⟩)
          else none

/-- **Span-conditional computable special soundness of `rangeProofReduction` (Algorithm 6,
`main.tex:719-746`)**: assuming `hP : P = vectorCommit (prm.gM ∘ finToClog) v` (because verbatim
Algorithm 6 does not verify `P ∈ span(gM)` as a postcondition; see `alg6_zero_dlog_forgery_prob1`
in `ProtocolRefutations.lean` for a probability-1 zero-DLog counterexample to the `\Ensure` at
`main.tex:729`, and `repairedRangeProofReduction_sound` in `PureIpaAndRepairedPrimitives.lean`
for an unconditional repair enforcing `P ∈ span(gM)`), `rangeProofExtract v tr` either certifies
`∀ j, ∃ x < 2^n, v j = (x : F)` (`none`) or returns a concrete valid
`RangeProofDLogRelTuple` (`some rel`). -/
theorem rangeProofReduction_sound_of_span {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P : G) (v : Fin m → F) (hP : P = vectorCommit (prm.gM ∘ finToClog) v)
    (tr : RangeProofTranscriptTree m n F G) (hval : tr.ValidChallenges)
    (hacc : ∀ iy iz s₁ p₁ s₂ p₂,
      (rangeProofReduction (F := F) prm).verifier.outputOn P
        (tr.transcriptAt iy iz s₁ p₁ s₂ p₂) = some ()) :
    match rangeProofExtract v tr with
    | none => ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F)
    | some rel => rel.Valid prm := by
  let iy₀ : Fin (2 ^ Nat.clog 2 (m * n)) := ⟨0, Nat.pow_pos (by decide)⟩
  let iz₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  have hpt0 := rangeProofPoint_extract prm P v hP tr hval hacc iy₀ iz₀
  dsimp only [rangeProofExtract]
  cases h0 : rangeProofPointExtract v tr iy₀ iz₀ with
  | inr rel₀ => dsimp only at hpt0 ⊢; rw [h0] at hpt0; exact hpt0
  | inl aLR₀ =>
    obtain ⟨aL₀, aR₀⟩ := aLR₀
    dsimp only at hpt0 ⊢; rw [h0] at hpt0
    cases hfind : findSomeFin (fun iy : Fin (2 ^ Nat.clog 2 (m * n)) =>
        findSomeFin (fun iz : Fin (m + 2) =>
          match rangeProofPointExtract v tr iy iz with
          | Sum.inr rel => some rel
          | Sum.inl (aL, aR) =>
            if finFunNe aL aL₀ || finFunNe aR aR₀ then
              some (.mnRel ⟨aL - aL₀, aR - aR₀, 0⟩)
            else none)) with
    | some rel =>
      obtain ⟨iy, hiy⟩ := findSomeFin_eq_some _ rel hfind
      obtain ⟨iz, hiz⟩ := findSomeFin_eq_some _ rel hiy
      have hpt := rangeProofPoint_extract prm P v hP tr hval hacc iy iz
      cases hpi : rangeProofPointExtract v tr iy iz with
      | inr rel' => rw [hpi] at hiz hpt; cases hiz; exact hpt
      | inl aLR =>
        obtain ⟨aL, aR⟩ := aLR
        rw [hpi] at hiz hpt; dsimp only at hiz; split_ifs at hiz with hne; cases hiz
        have hne' : aL ≠ aL₀ ∨ aR ≠ aR₀ ∨ (0 : F) ≠ 0 := by
          simp only [Bool.or_eq_true, finFunNe_eq_true_iff] at hne
          exact hne.elim Or.inl (fun h => Or.inr (Or.inl h))
        have hcomm : pedersenVecCommit prm.gMN prm.hMN aL aR + (0 : F) • prm.u =
            pedersenVecCommit prm.gMN prm.hMN aL₀ aR₀ + (0 : F) • prm.u := by
          rw [zero_smul, add_zero, add_zero, ← hpt.1, ← hpt0.1]
        simpa only [RangeProofDLogRelTuple.Valid, DLogRelTuple.valid_iff, sub_zero] using
          pedersenVecCommit_eq_implies_dlogRel prm.gMN prm.hMN prm.u hne' hcomm
    | none =>
      rw [findSomeFin_eq_none] at hfind
      have hsame : ∀ iy iz, MvPolynomial.eval ![(tr.ys iy : F), tr.zs iz]
          (rangeErrorPolyFull aL₀ aR₀ v) = 0 := by
        intro iy iz
        have hiz := (findSomeFin_eq_none _).mp (hfind iy) iz
        have hpt := rangeProofPoint_extract prm P v hP tr hval hacc iy iz
        cases hpi : rangeProofPointExtract v tr iy iz with
        | inr rel' => rw [hpi] at hiz; cases hiz
        | inl aLR =>
          obtain ⟨aL, aR⟩ := aLR
          rw [hpi] at hiz hpt; dsimp only at hiz; split_ifs at hiz with hne
          have hfalse : (finFunNe aL aL₀ || finFunNe aR aR₀) = false :=
            Bool.eq_false_iff.mpr hne
          simp only [Bool.or_eq_false_iff, finFunNe_eq_false_iff] at hfalse
          rw [← hfalse.1, ← hfalse.2]; exact hpt.2
      exact forall_range_of_rangeErrorPolyFull_eq_zero aL₀ aR₀ v
        (rangeErrorPolyFull_eq_zero_of_grid aL₀ aR₀ v tr.ys hval.1 tr.zs hval.2.1 hsame)

/-- Computable candidate pair extractor for `RangeProofIpaCheats` at a fixed `(y, z, q)` node:
returns explicit `(IPA₁ candidate, IPA₂ candidate)` `RangeProofDLogRelTuple`s computed strictly
from transcript field scalars. -/
@[expose] def rangeProofIpaCheatsPairExtract {m n : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (v : Fin m → F) (y : Fˣ) (z q : F)
    (tr₁ : IpaTranscriptTree F G (Nat.clog 2 m))
    (tr₂ : IpaTranscriptTree F G (Nat.clog 2 (m * n))) :
    RangeProofDLogRelTuple m n F × RangeProofDLogRelTuple m n F :=
  let cand1 : RangeProofDLogRelTuple m n F :=
    match ipaReductionExtract q tr₁ with
    | Sum.inr rel₁ => .mRel rel₁
    | Sum.inl (a₁, b₁) => .mRel ⟨a₁ - padPow2 0 v, b₁ - padPow2 0 (zPowVec z), 0⟩
  let cand2 : RangeProofDLogRelTuple m n F :=
    match ipaReductionExtract (rangeDelta m n (y : F) z + z ^ 2 * q) tr₂ with
    | Sum.inr rel₂ => .mnRel (rel₂.scaleH (fun i => ((y : F)⁻¹) ^ i.val))
    | Sum.inl _ => .mnRel ⟨0, 0, 0⟩
  (cand1, cand2)

/-- **Pairwise bridge from `RangeProofIpaCheats` to `RangeProofDLogRelTuple`**: for any fixed
`(A, y, z, q)` and independent `2 × 4^v` transcript trees `(tr₁, tr₂)` whose joint leaves all
trigger `RangeProofIpaCheats`, at least one of the two explicitly constructed tuples returned by
`rangeProofIpaCheatsPairExtract` is valid. -/
theorem rangeProofIpaCheats_pair_implies_dlogRel {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P A : G) (v : Fin m → F) (hP : P = vectorCommit (prm.gM ∘ finToClog) v)
    (y : Fˣ) (z q : F)
    (tr₁ : IpaTranscriptTree F G (Nat.clog 2 m))
    (tr₂ : IpaTranscriptTree F G (Nat.clog 2 (m * n)))
    (hval₁ : tr₁.ValidChallenges) (hval₂ : tr₂.ValidChallenges)
    (hcheat : ∀ s₁ p₁ s₂ p₂,
      RangeProofIpaCheats prm P v
        (mkRangeProofTranscript A y z q (tr₁.transcriptAt s₁ p₁) (tr₂.transcriptAt s₂ p₂))) :
    let res := rangeProofIpaCheatsPairExtract v y z q tr₁ tr₂
    res.1.Valid prm ∨ res.2.Valid prm := by
  let hdisj := fun s₁ p₁ s₂ p₂ =>
    (rangeProofIpaCheats_mk_iff prm P A y z q v _ _).mp (hcheat s₁ p₁ s₂ p₂)
  dsimp only [rangeProofIpaCheatsPairExtract]
  by_cases hAll₁ : ∀ s₁ p₁,
      (ipaReduction (F := F) (G := G) (Nat.clog 2 m)).verifier.outputOn
        ⟨prm.gM, prm.hM, prm.u, P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z), q⟩
        (tr₁.transcriptAt s₁ p₁) = some () ∧ q ≠ rangeQ z v
  · refine Or.inl ?_
    have hipa1 := ipaReduction_tree_extract
      ⟨prm.gM, prm.hM, prm.u, P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z), q⟩
      tr₁ hval₁ (fun s₁ p₁ => (hAll₁ s₁ p₁).1)
    cases hres1 : ipaReductionExtract q tr₁ with
    | inr rel₁ => dsimp only at hipa1 ⊢; rw [hres1] at hipa1; exact hipa1
    | inl ab₁ =>
      obtain ⟨a₁, b₁⟩ := ab₁
      dsimp only at hipa1 ⊢; rw [hres1] at hipa1
      have hPhon : P + vectorCommit (prm.hM ∘ finToClog) (zPowVec z) =
          pedersenVecCommit prm.gM prm.hM (padPow2 0 v) (padPow2 0 (zPowVec z)) := by
        rw [pedersenVecCommit_padPow2, pedersenVecCommit_def, hP]
      have hne : a₁ ≠ padPow2 0 v ∨ b₁ ≠ padPow2 0 (zPowVec z) ∨ (0 : F) ≠ 0 := by
        by_contra hcon; push Not at hcon
        apply (hAll₁ false (fun _ => 0)).2
        rw [hipa1.2, hcon.1, hcon.2.1, vecInner_padPow2, rangeQ_def, vecInner_def, vecInner_def]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hcomm : pedersenVecCommit prm.gM prm.hM a₁ b₁ + (0 : F) • prm.u =
          pedersenVecCommit prm.gM prm.hM (padPow2 0 v) (padPow2 0 (zPowVec z)) +
            (0 : F) • prm.u := by
        rw [zero_smul, add_zero, add_zero, ← hipa1.1, hPhon]
      simpa only [RangeProofDLogRelTuple.Valid, DLogRelTuple.valid_iff, sub_zero] using
        pedersenVecCommit_eq_implies_dlogRel prm.gM prm.hM prm.u hne hcomm
  · refine Or.inr ?_
    push Not at hAll₁
    obtain ⟨s₁₀, p₁₀, hn₁⟩ := hAll₁
    let hAll₂ := fun s₂ p₂ => (hdisj s₁₀ p₁₀ s₂ p₂).resolve_left fun h => h.2 (hn₁ h.1)
    have hipa2 := ipaReduction_tree_extract
      ⟨prm.gMN, fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i, prm.u,
        rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
          (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z,
        rangeDelta m n (y : F) z + z ^ 2 * q⟩
      tr₂ hval₂ (fun s₂ p₂ => (hAll₂ s₂ p₂).1)
    cases hres2 : ipaReductionExtract (rangeDelta m n (y : F) z + z ^ 2 * q) tr₂ with
    | inr rel₂ =>
      dsimp only at hipa2 ⊢; rw [hres2] at hipa2
      exact DLogRelTuple.Valid_scaleH (fun i => pow_ne_zero _ (inv_ne_zero y.ne_zero)) hipa2
    | inl lr =>
      obtain ⟨ℓ, r⟩ := lr
      dsimp only at hipa2 ⊢; rw [hres2] at hipa2
      obtain ⟨hA_eq, hL_eq, hR_eq⟩ :=
        rangeProof_lift_aL_aR_eq prm.gMN prm.hMN A y z ℓ r hipa2.1
      exfalso; apply (hAll₂ false (fun _ => 0)).2 _ _ hA_eq
      rw [hL_eq, hR_eq, hipa2.2]

/-- Computable candidate pair extractor for `RangeProofIpaCheats` over a full
`RangeProofTranscriptTree`. -/
@[expose] def rangeProofIpaCheatsTreeExtract {m n : ℕ} {F G : Type} [Field F] [DecidableEq F]
    (v : Fin m → F) (tr : RangeProofTranscriptTree m n F G) :
    RangeProofDLogRelTuple m n F × RangeProofDLogRelTuple m n F :=
  let iy₀ : Fin (2 ^ Nat.clog 2 (m * n)) := ⟨0, Nat.pow_pos (by decide)⟩
  let iz₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  rangeProofIpaCheatsPairExtract v (tr.ys iy₀) (tr.zs iz₀) (tr.node iy₀ iz₀).1
    (tr.node iy₀ iz₀).2.1 (tr.node iy₀ iz₀).2.2

/-- Simplification of `(rangeProofIpaCheatsTreeExtract v tr).2` when `IPA₂` yields `Sum.inr`. -/
theorem rangeProofIpaCheatsTreeExtract_snd_of_inr {m n : ℕ} {F G : Type} [Field F]
    [DecidableEq F] (v : Fin m → F) (tr : RangeProofTranscriptTree m n F G)
    {rel₂ : DLogRelTuple (Fin (2 ^ Nat.clog 2 (m * n))) F}
    (hres : ipaReductionExtract (rangeDelta m n (tr.ys ⟨0, Nat.pow_pos (by decide)⟩ : F)
      (tr.zs ⟨0, Nat.succ_pos _⟩) + (tr.zs ⟨0, Nat.succ_pos _⟩) ^ 2 *
        (tr.node ⟨0, Nat.pow_pos (by decide)⟩ ⟨0, Nat.succ_pos _⟩).1)
      (tr.node ⟨0, Nat.pow_pos (by decide)⟩ ⟨0, Nat.succ_pos _⟩).2.2 = Sum.inr rel₂) :
    (rangeProofIpaCheatsTreeExtract v tr).2 =
      .mnRel (rel₂.scaleH fun i => ((tr.ys ⟨0, Nat.pow_pos (by decide)⟩ : F)⁻¹) ^ i.val) := by
  rcases tr with ⟨_, _, _, _⟩
  simp only [rangeProofIpaCheatsTreeExtract, rangeProofIpaCheatsPairExtract, hres]

/-- **Full-tree bridge from `RangeProofIpaCheats` to `RangeProofDLogRelTuple`**: any
`RangeProofTranscriptTree` whose leaves all trigger `RangeProofIpaCheats` yields at least one
valid tuple in `rangeProofIpaCheatsTreeExtract v tr`. -/
theorem rangeProofIpaCheats_tree_implies_dlogRel {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (P : G) (v : Fin m → F) (hP : P = vectorCommit (prm.gM ∘ finToClog) v)
    (tr : RangeProofTranscriptTree m n F G) (hval : tr.ValidChallenges)
    (hcheat : ∀ iy iz s₁ p₁ s₂ p₂,
      RangeProofIpaCheats prm P v (tr.transcriptAt iy iz s₁ p₁ s₂ p₂)) :
    let res := rangeProofIpaCheatsTreeExtract v tr
    res.1.Valid prm ∨ res.2.Valid prm :=
  let iy₀ : Fin (2 ^ Nat.clog 2 (m * n)) := ⟨0, Nat.pow_pos (by decide)⟩
  let iz₀ : Fin (m + 2) := ⟨0, Nat.succ_pos _⟩
  rangeProofIpaCheats_pair_implies_dlogRel prm P tr.A v hP (tr.ys iy₀) (tr.zs iz₀)
    (tr.node iy₀ iz₀).1 (tr.node iy₀ iz₀).2.1 (tr.node iy₀ iz₀).2.2
    (hval.2.2 iy₀ iz₀).1 (hval.2.2 iy₀ iz₀).2 (hcheat iy₀ iz₀)

/-- Communication count (elements in `G` and `F`) of Algorithm 6 (`main.tex:719-746`):
`A ∈ G`, `q ∈ F`, plus the two IPA subprotocol calls (`O(log(mn))`). -/
@[expose] def rangeProofCommElems (m n : ℕ) : ℕ :=
  2 + ipaCommElems (Nat.clog 2 m) + ipaCommElems (Nat.clog 2 (m * n))

/-- Prover operations of Algorithm 6 (`O(mn)`). -/
@[expose] def rangeProofProverOps (m n : ℕ) : ℕ :=
  5 * (m * n) + m + ipaProverOps (Nat.clog 2 m) + ipaProverOps (Nat.clog 2 (m * n))

/-- Verifier operations of Algorithm 6 (`O(mn)`). -/
@[expose] def rangeProofVerifierOps (m n : ℕ) : ℕ :=
  2 * (m * n) + 2 * m + ipaVerifierOps (Nat.clog 2 m) + ipaVerifierOps (Nat.clog 2 (m * n))

/-- `rangeProofCommElems m n` is `O(log m + log(mn))`. -/
theorem rangeProofCommElems_eq (m n : ℕ) :
    rangeProofCommElems m n = 6 + 2 * Nat.clog 2 m + 2 * Nat.clog 2 (m * n) := by
  simp only [rangeProofCommElems, ipaCommElems_def]; omega

/-- `rangeProofProverOps m n` is `O(m * n)` for `1 ≤ m, 1 ≤ n`. -/
theorem rangeProofProverOps_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rangeProofProverOps m n ≤ 54 * (m * n) := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hle_m : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have hc1 := pow_clog_two_le hm; have hc2 := pow_clog_two_le hmn
  have hi1 := ipaProverOps_le (Nat.clog 2 m); have hi2 := ipaProverOps_le (Nat.clog 2 (m * n))
  unfold rangeProofProverOps; nlinarith

/-- Lower bound on `rangeProofVerifierOps m n`. -/
theorem rangeProofVerifierOps_ge_mul (m n : ℕ) :
    m * n ≤ rangeProofVerifierOps m n := by
  unfold rangeProofVerifierOps; omega

/-- `rangeProofVerifierOps m n` is `O(m * n)` for `1 ≤ m, 1 ≤ n`. -/
theorem rangeProofVerifierOps_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    rangeProofVerifierOps m n ≤ 44 * (m * n) := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hle_m : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have hc1 := pow_clog_two_le hm; have hc2 := pow_clog_two_le hmn
  have hi1 := ipaVerifierOps_le (Nat.clog 2 m); have hi2 := ipaVerifierOps_le (Nat.clog 2 (m * n))
  unfold rangeProofVerifierOps; nlinarith

end Papers.arxiv_2505_17623
