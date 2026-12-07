module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.LdrDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Decision Rule LP Reformulation (Proposition 2, `arXiv:2509.07387`)

Formalization of Proposition 2 and Appendix B.2 of Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi
Shi, *Dynamic Redeployment
of Nurses Across Hospitals: A Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Affine algebraic decompositions**: exact separation of constant intercepts and linear demand
   slopes `ldr_epigraphDeployCost_eq`, `ldr_activeOut_eq`, `ldr_activeIn_eq`, and
   `ldr_shortage_le_iff`.
2. **Exact semi-infinite-to-LP equivalence (`prop_ldr_singlepolicy_reformulation`)**: applying
   sample-independent box strong duality (`forall_sroUncertaintySet_linear_le_iff_exists_dual`) to
   every constraint block (`epi`, `cap`, `sho`, `eme`, `nnb`, `nnx`, `nny`) yields exact equivalence
   between the semi-infinite LDR SRO program and the repaired deterministic LP (`IsLdrLpFeasible`).

Optimal-value (`sInf`) equivalences (`prop_ldr_lp_inf_eq`, `prop_reformulation_inf_le_ldr_lp_inf`)
follow in `LdrInfEquiv.lean`.

## Main declarations

- `Papers.arxiv_2509_07387.ldr_epigraphDeployCost_eq`,
  `Papers.arxiv_2509_07387.epigraphDeployCost_ldr_bddAbove`.
- `Papers.arxiv_2509_07387.prop_ldr_singlepolicy_reformulation`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 4.3 Proposition 2
  (L1318–1378) and Appendix B.2 (L2551–2776).

## Formalization Notes

- For compiling witnesses to literal Proposition 2 sign/term discrepancies (`- s_t^i y_t^{0,i}`,
  un-absorbed `ζ_t^i`, spurious `ζ` factors in slope equations, and omitted `(ν^{nnx}, ψ^{nnx})`
  nonnegativity declarations), see `Discrepancies.lean` and `README.md#formalization-notes`.

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

section LdrLpReformulation

variable {L T : ℕ}

/-! ### 1. Affine Algebraic Decompositions for LDR Constraints -/

/-- Exact affine decomposition of `epigraphDeployCost` under linear decision rules `(bP, xP, yP)`
into linear demand slope `ldrEpigraphSlope` and intercept `ldrEpigraphConst`. -/
lemma ldr_epigraphDeployCost_eq (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (bP xP : LdrTensor L T) (yP : LdrScalar L T) (ζ : DemandMatrix L T) :
    epigraphDeployCost spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ) (evalLdrScalar yP ζ) =
      (∑ k : Fin T, ∑ l : Fin L, ldrEpigraphSlope spec bP xP yP k l * ζ k l) +
      ldrEpigraphConst spec a bP xP yP := by
  rw [epigraphDeployCost_def, ldrEpigraphConst_def]
  simp_rw [dailyEpigraphDeployCost_def, evalLdrTensor_def, evalLdrScalar_def, ldrEpigraphSlope_def]
  have hterm (m : Fin T) :
      (∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec m i j *
            (xP.const m i j +
              ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) +
          cancelAdjUnitCost spec m i j *
            ((xP.const m i j +
                ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) -
              (bP.const m i j +
                ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then bP.slope m k l i j * ζ k l else 0) +
              a m i j)) +
       ∑ i : Fin L, spec.shortageCost m i *
         (yP.const m i +
           ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then yP.slope m k l i * ζ k l else 0)) =
      (∑ k : Fin T, ∑ l : Fin L,
        (if k ≤ m then
          ∑ i : Fin L, ((∑ j : Fin L,
            (emergencyUnitCost spec m i j * xP.slope m k l i j +
              cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j))) +
            spec.shortageCost m i * yP.slope m k l i)
        else 0) * ζ k l) +
      ∑ i : Fin L, ((∑ j : Fin L,
        (emergencyUnitCost spec m i j * xP.const m i j +
          cancelAdjUnitCost spec m i j * (xP.const m i j - bP.const m i j + a m i j))) +
        spec.shortageCost m i * yP.const m i) := by
    have hconst :
        ∑ i : Fin L, ((∑ j : Fin L,
          (emergencyUnitCost spec m i j * xP.const m i j +
            cancelAdjUnitCost spec m i j * (xP.const m i j - bP.const m i j + a m i j))) +
          spec.shortageCost m i * yP.const m i) =
        ∑ i : Fin L, ∑ j : Fin L,
          (emergencyUnitCost spec m i j * xP.const m i j +
            cancelAdjUnitCost spec m i j * (xP.const m i j - bP.const m i j + a m i j)) +
        ∑ i : Fin L, spec.shortageCost m i * yP.const m i :=
      Finset.sum_add_distrib
    rw [hconst]
    have hA :
        (∑ i : Fin L, ∑ j : Fin L,
          (emergencyUnitCost spec m i j *
              (xP.const m i j +
                ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) +
            cancelAdjUnitCost spec m i j *
              ((xP.const m i j +
                  ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) -
                (bP.const m i j +
                  ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then bP.slope m k l i j * ζ k l else 0) +
                a m i j))) =
        (∑ k : Fin T, ∑ l : Fin L,
          ∑ i : Fin L, ∑ j : Fin L,
            if k ≤ m then
              (emergencyUnitCost spec m i j * xP.slope m k l i j +
                cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
            else 0) +
        ∑ i : Fin L, ∑ j : Fin L,
          (emergencyUnitCost spec m i j * xP.const m i j +
            cancelAdjUnitCost spec m i j * (xP.const m i j - bP.const m i j + a m i j)) := by
      have h1 (i j : Fin L) :
          emergencyUnitCost spec m i j *
              (xP.const m i j +
                ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) +
            cancelAdjUnitCost spec m i j *
              ((xP.const m i j +
                  ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) -
                (bP.const m i j +
                  ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then bP.slope m k l i j * ζ k l else 0) +
                a m i j) =
          (∑ k : Fin T, ∑ l : Fin L,
            if k ≤ m then
              (emergencyUnitCost spec m i j * xP.slope m k l i j +
                cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
            else 0) +
          (emergencyUnitCost spec m i j * xP.const m i j +
            cancelAdjUnitCost spec m i j * (xP.const m i j - bP.const m i j + a m i j)) := by
        rw [mul_add, Finset.mul_sum, show ((xP.const m i j +
            ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) -
            (bP.const m i j +
              ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then bP.slope m k l i j * ζ k l else 0) +
            a m i j) = (xP.const m i j - bP.const m i j + a m i j) +
            ∑ k : Fin T,
              ((∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) -
                ∑ l : Fin L, if k ≤ m then bP.slope m k l i j * ζ k l else 0) by
              rw [Finset.sum_sub_distrib]; ring,
          mul_add, Finset.mul_sum]
        have hlin :
            ∑ k : Fin T, emergencyUnitCost spec m i j *
                (∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) +
              ∑ k : Fin T, cancelAdjUnitCost spec m i j *
                ((∑ l : Fin L, if k ≤ m then xP.slope m k l i j * ζ k l else 0) -
                  ∑ l : Fin L, if k ≤ m then bP.slope m k l i j * ζ k l else 0) =
            ∑ k : Fin T, ∑ l : Fin L,
              if k ≤ m then
                (emergencyUnitCost spec m i j * xP.slope m k l i j +
                  cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) *
                  ζ k l
              else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> ring
        linarith
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      calc ∑ i : Fin L, ∑ j : Fin L, ∑ k : Fin T, ∑ l : Fin L,
              (if k ≤ m then
                (emergencyUnitCost spec m i j * xP.slope m k l i j +
                  cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
              else 0)
          = ∑ i : Fin L, ∑ k : Fin T, ∑ j : Fin L, ∑ l : Fin L,
              (if k ≤ m then
                (emergencyUnitCost spec m i j * xP.slope m k l i j +
                  cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
              else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin T, ∑ i : Fin L, ∑ j : Fin L, ∑ l : Fin L,
              (if k ≤ m then
                (emergencyUnitCost spec m i j * xP.slope m k l i j +
                  cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
              else 0) := Finset.sum_comm
        _ = ∑ k : Fin T, ∑ i : Fin L, ∑ l : Fin L, ∑ j : Fin L,
              (if k ≤ m then
                (emergencyUnitCost spec m i j * xP.slope m k l i j +
                  cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
              else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k : Fin T, ∑ l : Fin L, ∑ i : Fin L, ∑ j : Fin L,
              (if k ≤ m then
                (emergencyUnitCost spec m i j * xP.slope m k l i j +
                  cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
              else 0) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have hB :
        (∑ i : Fin L, spec.shortageCost m i *
          (yP.const m i +
            ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then yP.slope m k l i * ζ k l else 0)) =
        (∑ k : Fin T, ∑ l : Fin L, ∑ i : Fin L,
          if k ≤ m then spec.shortageCost m i * yP.slope m k l i * ζ k l else 0) +
        ∑ i : Fin L, spec.shortageCost m i * yP.const m i := by
      have h1 (i : Fin L) :
          spec.shortageCost m i *
            (yP.const m i +
              ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then yP.slope m k l i * ζ k l else 0) =
          (∑ k : Fin T, ∑ l : Fin L,
            if k ≤ m then spec.shortageCost m i * yP.slope m k l i * ζ k l else 0) +
          spec.shortageCost m i * yP.const m i := by
        rw [mul_add, Finset.mul_sum]
        have hlin :
            ∑ k : Fin T, spec.shortageCost m i *
                ∑ l : Fin L, (if k ≤ m then yP.slope m k l i * ζ k l else 0) =
            ∑ k : Fin T, ∑ l : Fin L,
              if k ≤ m then spec.shortageCost m i * yP.slope m k l i * ζ k l else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          split_ifs <;> ring
        linarith
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    rw [hA, hB]
    have hkl :
        (∑ k : Fin T, ∑ l : Fin L,
          ∑ i : Fin L, ∑ j : Fin L,
            if k ≤ m then
              (emergencyUnitCost spec m i j * xP.slope m k l i j +
                cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j)) * ζ k l
            else 0) +
        (∑ k : Fin T, ∑ l : Fin L, ∑ i : Fin L,
          if k ≤ m then spec.shortageCost m i * yP.slope m k l i * ζ k l else 0) =
        ∑ k : Fin T, ∑ l : Fin L,
          (if k ≤ m then
            ∑ i : Fin L, ((∑ j : Fin L,
              (emergencyUnitCost spec m i j * xP.slope m k l i j +
                cancelAdjUnitCost spec m i j * (xP.slope m k l i j - bP.slope m k l i j))) +
              spec.shortageCost m i * yP.slope m k l i)
          else 0) * ζ k l := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with hkm
      · rw [Finset.sum_mul]
        simp_rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
        simp only [add_mul, Finset.sum_add_distrib]
      · simp
    linarith
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul]

private lemma ldr_activeWindow_sum_eq (ζ : DemandMatrix L T) (t : Fin T) (ω : Fin L → ℕ)
    (b0 : Fin L → Fin T → ℝ) (b1 : Fin L → Fin T → Fin T → Fin L → ℝ) :
    (∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t,
      (b0 j m + ∑ k : Fin T, ∑ l : Fin L, if k ≤ m then b1 j m k l * ζ k l else 0)) =
      (∑ k : Fin T, ∑ l : Fin L,
        (∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t, if k ≤ m then b1 j m k l else 0) * ζ k l) +
      ∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t, b0 j m := by
  simp_rw [Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  calc ∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t,
          ∑ k : Fin T, ∑ l : Fin L, (if k ≤ m then b1 j m k l * ζ k l else 0)
      = ∑ j : Fin L, ∑ k : Fin T, ∑ m ∈ activeWindow (ω j) t,
          ∑ l : Fin L, (if k ≤ m then b1 j m k l * ζ k l else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : Fin T, ∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t,
          ∑ l : Fin L, (if k ≤ m then b1 j m k l * ζ k l else 0) := Finset.sum_comm
    _ = ∑ k : Fin T, ∑ l : Fin L,
          (∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t, if k ≤ m then b1 j m k l else 0) * ζ k l := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        calc ∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t,
                ∑ l : Fin L, (if k ≤ m then b1 j m k l * ζ k l else 0)
            = ∑ j : Fin L, ∑ l : Fin L, ∑ m ∈ activeWindow (ω j) t,
                (if k ≤ m then b1 j m k l * ζ k l else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ l : Fin L, ∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t,
                (if k ≤ m then b1 j m k l * ζ k l else 0) := Finset.sum_comm
          _ = ∑ l : Fin L, (∑ j : Fin L, ∑ m ∈ activeWindow (ω j) t,
                if k ≤ m then b1 j m k l else 0) * ζ k l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              split_ifs <;> ring

private lemma ldr_activeOut_eq (spec : NetworkSpec L T) (bP : LdrTensor L T)
    (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    activeOut spec (evalLdrTensor bP ζ) t i =
      (∑ k : Fin T, ∑ l : Fin L,
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
          if k ≤ m then bP.slope m k l i j else 0) * ζ k l) +
      ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j := by
  rw [activeOut_def]
  simp_rw [evalLdrTensor_def]
  exact ldr_activeWindow_sum_eq ζ t (fun j ↦ spec.minStay i j)
    (fun j m ↦ bP.const m i j) (fun j m k l ↦ bP.slope m k l i j)

private lemma ldr_activeIn_eq (spec : NetworkSpec L T) (bP : LdrTensor L T)
    (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    activeIn spec (evalLdrTensor bP ζ) t i =
      (∑ k : Fin T, ∑ l : Fin L,
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
          if k ≤ m then bP.slope m k l j i else 0) * ζ k l) +
      ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t, bP.const m j i := by
  rw [activeIn_def]
  simp_rw [evalLdrTensor_def]
  exact ldr_activeWindow_sum_eq ζ t (fun j ↦ spec.minStay j i)
    (fun j m ↦ bP.const m j i) (fun j m k l ↦ bP.slope m k l j i)

private lemma ldr_demandAt_eq (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    ζ t i = ∑ k : Fin T, ∑ l : Fin L, (if k = t ∧ l = i then (1 : ℝ) else 0) * ζ k l := by
  rw [Finset.sum_eq_single t]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      simp [hli]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · intro k _ hkt
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hkt]
  · intro ht
    exact False.elim (ht (Finset.mem_univ t))

private lemma ldr_shortage_le_iff (spec : NetworkSpec L T) (bP : LdrTensor L T) (yP : LdrScalar L T)
    (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    staffingImbalance spec (evalLdrTensor bP ζ) ζ t i ≤ evalLdrScalar yP ζ t i ↔
      ∑ k : Fin T, ∑ l : Fin L,
        ((if k = t ∧ l = i then (1 : ℝ) else 0) +
          (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
            if k ≤ m then bP.slope m k l i j else 0) -
          (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
            if k ≤ m then bP.slope m k l j i else 0) -
          (if k ≤ t then yP.slope t k l i else 0)) * ζ k l ≤
      yP.const t i + (spec.capacity i -
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j) +
        (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t, bP.const m j i)) := by
  rw [staffingImbalance_def, ldr_activeOut_eq, ldr_activeIn_eq, evalLdrScalar_def]
  nth_rw 1 [ldr_demandAt_eq ζ t i]
  have hL :
      ∑ k : Fin T, ∑ l : Fin L,
        ((if k = t ∧ l = i then (1 : ℝ) else 0) +
          (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
            if k ≤ m then bP.slope m k l i j else 0) -
          (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
            if k ≤ m then bP.slope m k l j i else 0) -
          (if k ≤ t then yP.slope t k l i else 0)) * ζ k l =
      (∑ k : Fin T, ∑ l : Fin L, (if k = t ∧ l = i then (1 : ℝ) else 0) * ζ k l) +
        (∑ k : Fin T, ∑ l : Fin L,
          (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
            if k ≤ m then bP.slope m k l i j else 0) * ζ k l) -
        (∑ k : Fin T, ∑ l : Fin L,
          (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
            if k ≤ m then bP.slope m k l j i else 0) * ζ k l) -
        (∑ k : Fin T, ∑ l : Fin L, if k ≤ t then yP.slope t k l i * ζ k l else 0) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  rw [hL]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Boundedness above of `epigraphDeployCost` on any `sroUncertaintySet (ξ₀)` under linear decision
rules `(bP, xP, yP)`. -/
theorem epigraphDeployCost_ldr_bddAbove (spec : NetworkSpec L T) (a : TransferSchedule L T)
    (bP xP : LdrTensor L T) (yP : LdrScalar L T) (ξ₀ : DemandMatrix L T) (ε : ℝ) :
    BddAbove ((fun ζ ↦ epigraphDeployCost spec a (evalLdrTensor bP ζ)
      (evalLdrTensor xP ζ) (evalLdrScalar yP ζ)) '' sroUncertaintySet ξ₀ ε) := by
  let β := ldrEpigraphSlope spec bP xP yP
  refine ⟨(∑ k : Fin T, ∑ l : Fin L,
      (max (β k l) 0 * boxUpper ξ₀ ε k l - max (-β k l) 0 * boxLower ξ₀ ε k l)) +
    ldrEpigraphConst spec a bP xP yP, ?_⟩
  rintro _ ⟨ζ, hζ, rfl⟩
  dsimp only
  rw [ldr_epigraphDeployCost_eq]
  refine add_le_add (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_) le_rfl
  have hlu := mem_sroUncertaintySet_iff.mp hζ k l
  rcases le_total 0 (β k l) with hβ | hβ
  · rw [max_eq_left hβ, max_eq_right (neg_nonpos.mpr hβ), zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left hlu.2 hβ
  · rw [max_eq_right hβ, max_eq_left (neg_nonneg.mpr hβ), zero_mul, zero_sub]
    have h1 : (-β k l) * boxLower ξ₀ ε k l ≤ (-β k l) * ζ k l :=
      mul_le_mul_of_nonneg_left hlu.1 (neg_nonneg.mpr hβ)
    linarith

/-! ### 2. Factored Box-Duality Currying Helper and Proposition 2 Equivalence -/

private lemma exists_dual_curried_iff {N : ℕ} {α : Type*}
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (P : α → DemandMatrix L T → Prop)
    (β : α → Fin T → Fin L → ℝ) (γ : α → Fin N → ℝ)
    (hiff : ∀ x : α,
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε, P x ζ) ↔
      ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        ∑ k : Fin T, ∑ l : Fin L, β x k l * ζ k l ≤ γ x n) :
    (∀ (x : α) (n : Fin N), ∀ ζ ∈ sroUncertaintySet (ξ n) ε, P x ζ) ↔
      ∃ nu psi : Fin T → Fin L → α → ℝ,
        (∀ k l x, 0 ≤ nu k l x) ∧ (∀ k l x, 0 ≤ psi k l x) ∧
        (∀ k l x, nu k l x - psi k l x = β x k l) ∧
        ∀ n x,
          ∑ k : Fin T, ∑ l : Fin L,
            (nu k l x * boxUpper (ξ n) ε k l - psi k l x * boxLower (ξ n) ε k l) ≤ γ x n := by
  constructor
  · intro h
    have hch (x : α) : ∃ nu ψ : Fin T → Fin L → ℝ,
        (∀ k l, 0 ≤ nu k l) ∧ (∀ k l, 0 ≤ ψ k l) ∧
        (∀ k l, nu k l - ψ k l = β x k l) ∧
        ∀ n : Fin N, ∑ k : Fin T, ∑ l : Fin L,
          (nu k l * boxUpper (ξ n) ε k l - ψ k l * boxLower (ξ n) ε k l) ≤ γ x n :=
      (forall_sroUncertaintySet_linear_le_iff_exists_dual ξ hξ hε (β x) (γ x)).mp
        ((hiff x).mp (h x))
    choose nu' hch' using hch
    choose ψ' hnu0 hψ0 heq hsum using hch'
    exact ⟨fun k l x ↦ nu' x k l, fun k l x ↦ ψ' x k l,
      fun k l x ↦ hnu0 x k l, fun k l x ↦ hψ0 x k l,
      fun k l x ↦ heq x k l, fun n x ↦ hsum x n⟩
  · rintro ⟨nu, psi, hnu0, hψ0, heq, hsum⟩ x
    exact (hiff x).mpr ((forall_sroUncertaintySet_linear_le_iff_exists_dual ξ hξ hε
        (β x) (γ x)).mpr
      ⟨fun k l ↦ nu k l x, fun k l ↦ psi k l x, fun k l ↦ hnu0 k l x,
        fun k l ↦ hψ0 k l x, fun k l ↦ heq k l x, fun n ↦ hsum n x⟩)

private lemma exists_dual_ti_iff {N : ℕ}
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (P : Fin T → Fin L → DemandMatrix L T → Prop)
    (β : Fin T → Fin L → Fin T → Fin L → ℝ) (γ : Fin T → Fin L → Fin N → ℝ)
    (hiff : ∀ t i,
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε, P t i ζ) ↔
      ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        ∑ k : Fin T, ∑ l : Fin L, β t i k l * ζ k l ≤ γ t i n) :
    (∀ (t : Fin T) (i : Fin L) (n : Fin N), ∀ ζ ∈ sroUncertaintySet (ξ n) ε, P t i ζ) ↔
      ∃ nu psi : Fin T → Fin L → Fin T → Fin L → ℝ,
        (∀ k l t i, 0 ≤ nu k l t i) ∧ (∀ k l t i, 0 ≤ psi k l t i) ∧
        (∀ k l t i, nu k l t i - psi k l t i = β t i k l) ∧
        ∀ n t i,
          ∑ k : Fin T, ∑ l : Fin L,
            (nu k l t i * boxUpper (ξ n) ε k l - psi k l t i * boxLower (ξ n) ε k l) ≤ γ t i n := by
  have hcur := exists_dual_curried_iff ξ hξ hε (fun x : Fin T × Fin L ↦ P x.1 x.2)
    (fun x ↦ β x.1 x.2) (fun x ↦ γ x.1 x.2) fun x ↦ hiff x.1 x.2
  refine Iff.trans ⟨fun h (x : Fin T × Fin L) ↦ h x.1 x.2, fun h t i ↦ h (t, i)⟩
    (Iff.trans hcur ?_)
  constructor
  · rintro ⟨nu, psi, h0, h1, h2, h3⟩
    exact ⟨fun k l t i ↦ nu k l (t, i), fun k l t i ↦ psi k l (t, i),
      fun k l t i ↦ h0 k l (t, i), fun k l t i ↦ h1 k l (t, i),
      fun k l t i ↦ h2 k l (t, i), fun n t i ↦ h3 n (t, i)⟩
  · rintro ⟨nu, psi, h0, h1, h2, h3⟩
    exact ⟨fun k l x ↦ nu k l x.1 x.2, fun k l x ↦ psi k l x.1 x.2,
      fun k l x ↦ h0 k l x.1 x.2, fun k l x ↦ h1 k l x.1 x.2,
      fun k l x ↦ h2 k l x.1 x.2, fun n x ↦ h3 n x.1 x.2⟩

private lemma exists_dual_tij_iff {N : ℕ}
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (P : Fin T → Fin L → Fin L → DemandMatrix L T → Prop)
    (β : Fin T → Fin L → Fin L → Fin T → Fin L → ℝ) (γ : Fin T → Fin L → Fin L → Fin N → ℝ)
    (hiff : ∀ t i j,
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε, P t i j ζ) ↔
      ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        ∑ k : Fin T, ∑ l : Fin L, β t i j k l * ζ k l ≤ γ t i j n) :
    (∀ (t : Fin T) (i j : Fin L) (n : Fin N), ∀ ζ ∈ sroUncertaintySet (ξ n) ε, P t i j ζ) ↔
      ∃ nu psi : Fin T → Fin L → Fin T → Fin L → Fin L → ℝ,
        (∀ k l t i j, 0 ≤ nu k l t i j) ∧ (∀ k l t i j, 0 ≤ psi k l t i j) ∧
        (∀ k l t i j, nu k l t i j - psi k l t i j = β t i j k l) ∧
        ∀ n t i j,
          ∑ k : Fin T, ∑ l : Fin L,
            (nu k l t i j * boxUpper (ξ n) ε k l - psi k l t i j * boxLower (ξ n) ε k l) ≤
              γ t i j n := by
  have hcur := exists_dual_curried_iff ξ hξ hε (fun x : Fin T × Fin L × Fin L ↦ P x.1 x.2.1 x.2.2)
    (fun x ↦ β x.1 x.2.1 x.2.2) (fun x ↦ γ x.1 x.2.1 x.2.2) fun x ↦ hiff x.1 x.2.1 x.2.2
  refine Iff.trans ⟨fun h (x : Fin T × Fin L × Fin L) ↦ h x.1 x.2.1 x.2.2,
    fun h t i j ↦ h (t, i, j)⟩ (Iff.trans hcur ?_)
  constructor
  · rintro ⟨nu, psi, h0, h1, h2, h3⟩
    exact ⟨fun k l t i j ↦ nu k l (t, i, j), fun k l t i j ↦ psi k l (t, i, j),
      fun k l t i j ↦ h0 k l (t, i, j), fun k l t i j ↦ h1 k l (t, i, j),
      fun k l t i j ↦ h2 k l (t, i, j), fun n t i j ↦ h3 n (t, i, j)⟩
  · rintro ⟨nu, psi, h0, h1, h2, h3⟩
    exact ⟨fun k l x ↦ nu k l x.1 x.2.1 x.2.2, fun k l x ↦ psi k l x.1 x.2.1 x.2.2,
      fun k l x ↦ h0 k l x.1 x.2.1 x.2.2, fun k l x ↦ h1 k l x.1 x.2.1 x.2.2,
      fun k l x ↦ h2 k l x.1 x.2.1 x.2.2, fun n x ↦ h3 n x.1 x.2.1 x.2.2⟩

private lemma evalLdrTensor_nonneg_lin_iff (p : LdrTensor L T) (ζ : DemandMatrix L T)
    (t : Fin T) (i j : Fin L) :
    0 ≤ evalLdrTensor p ζ t i j ↔
      ∑ k : Fin T, ∑ l : Fin L, (if k ≤ t then -p.slope t k l i j else 0) * ζ k l ≤
        p.const t i j := by
  rw [evalLdrTensor_def]
  have hlin : ∑ k : Fin T, ∑ l : Fin L, (if k ≤ t then -p.slope t k l i j else 0) * ζ k l =
      -(∑ k : Fin T, ∑ l : Fin L, if k ≤ t then p.slope t k l i j * ζ k l else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  rw [hlin]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Exact Semi-Infinite LDR Feasibility Equivalence**: assuming `IsNonnegDemand (ξ n)` for all
`n` and
`0 ≤ ε`, a decision rule `(a, bP, xP, yP)` with `IsLdrDiagZero bP` is feasible for the
semi-infinite LDR SRO problem with epigraph bounds `v : Fin N → ℝ` if and only if there exist dual
multipliers `duals : SroLdrDualVars L T` satisfying `IsLdrLpFeasible spec ξ ε a bP xP yP duals`
and the epigraph dual inequality for `v n`. -/
theorem prop_ldr_singlepolicy_reformulation {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n)) {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T) (bP xP : LdrTensor L T) (yP : LdrScalar L T)
    (v : Fin N → ℝ) :
    (IsPlannedFeasible spec a ∧
      IsLdrDiagZero bP ∧
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsDeployFeasible spec (evalLdrTensor bP ζ) ∧
        IsPointEpigraphFeasible spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ζ ∧
        epigraphDeployCost spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ≤ v n)) ↔
      ∃ duals : SroLdrDualVars L T,
        IsLdrLpFeasible spec ξ ε a bP xP yP duals ∧
        ∀ n : Fin N,
          ∑ k : Fin T, ∑ l : Fin L,
            (duals.nuEpi k l * boxUpper (ξ n) ε k l - duals.psiEpi k l * boxLower (ξ n) ε k l) +
          ldrEpigraphConst spec a bP xP yP ≤ v n := by
  have hepi :
      (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        epigraphDeployCost spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
          (evalLdrScalar yP ζ) ≤ v n) ↔
      ∃ nuEpi psiEpi : Fin T → Fin L → ℝ,
        (∀ k l, 0 ≤ nuEpi k l) ∧ (∀ k l, 0 ≤ psiEpi k l) ∧
        (∀ k l, nuEpi k l - psiEpi k l = ldrEpigraphSlope spec bP xP yP k l) ∧
        ∀ n : Fin N, ∑ k : Fin T, ∑ l : Fin L,
          (nuEpi k l * boxUpper (ξ n) ε k l - psiEpi k l * boxLower (ξ n) ε k l) +
          ldrEpigraphConst spec a bP xP yP ≤ v n := by
    have hrew :
        (∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
          epigraphDeployCost spec a (evalLdrTensor bP ζ) (evalLdrTensor xP ζ)
            (evalLdrScalar yP ζ) ≤ v n) ↔
        ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
          ∑ k : Fin T, ∑ l : Fin L, ldrEpigraphSlope spec bP xP yP k l * ζ k l ≤
            v n - ldrEpigraphConst spec a bP xP yP :=
      forall_congr' fun n ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ by
        rw [ldr_epigraphDeployCost_eq, le_sub_iff_add_le]
    rw [hrew, forall_sroUncertaintySet_linear_le_iff_exists_dual ξ hξ hε]
    refine exists_congr fun nuEpi ↦ exists_congr fun psiEpi ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall_congr' fun n ↦ by rw [le_sub_iff_add_le]
  have hcap := exists_dual_ti_iff ξ hξ hε
    (fun t i ζ ↦ activeOut spec (evalLdrTensor bP ζ) t i ≤ spec.capacity i)
    (fun t i k l ↦
      ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, if k ≤ m then bP.slope m k l i j else 0)
    (fun t i _ ↦
      spec.capacity i - ∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j)
    fun t i ↦ forall_congr' fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ by
      rw [ldr_activeOut_eq, le_sub_iff_add_le]
  have hsho := exists_dual_ti_iff ξ hξ hε
    (fun t i ζ ↦ staffingImbalance spec (evalLdrTensor bP ζ) ζ t i ≤ evalLdrScalar yP ζ t i)
    (fun t i k l ↦
      (if k = t ∧ l = i then (1 : ℝ) else 0) +
      (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t,
        if k ≤ m then bP.slope m k l i j else 0) -
      (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t,
        if k ≤ m then bP.slope m k l j i else 0) -
      (if k ≤ t then yP.slope t k l i else 0))
    (fun t i _ ↦ yP.const t i + (spec.capacity i -
      (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay i j) t, bP.const m i j) +
      (∑ j : Fin L, ∑ m ∈ activeWindow (spec.minStay j i) t, bP.const m j i)))
    fun t i ↦ forall_congr' fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦
      ldr_shortage_le_iff spec bP yP ζ t i
  have heme := exists_dual_tij_iff ξ hξ hε
    (fun t i j ζ ↦ evalLdrTensor bP ζ t i j - a t i j ≤ evalLdrTensor xP ζ t i j)
    (fun t i j k l ↦ if k ≤ t then bP.slope t k l i j - xP.slope t k l i j else 0)
    (fun t i j _ ↦ xP.const t i j - bP.const t i j + a t i j)
    fun t i j ↦ forall_congr' fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ by
      simp only [evalLdrTensor_def]
      have hlin : ∑ k : Fin T, ∑ l : Fin L,
          (if k ≤ t then bP.slope t k l i j - xP.slope t k l i j else 0) * ζ k l =
          (∑ k : Fin T, ∑ l : Fin L, if k ≤ t then bP.slope t k l i j * ζ k l else 0) -
          (∑ k : Fin T, ∑ l : Fin L, if k ≤ t then xP.slope t k l i j * ζ k l else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
      rw [hlin]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hnnb := exists_dual_tij_iff ξ hξ hε
    (fun t i j ζ ↦ 0 ≤ evalLdrTensor bP ζ t i j)
    (fun t i j k l ↦ if k ≤ t then -bP.slope t k l i j else 0)
    (fun t i j _ ↦ bP.const t i j)
    fun t i j ↦ forall_congr' fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦
      evalLdrTensor_nonneg_lin_iff bP ζ t i j
  have hnnx := exists_dual_tij_iff ξ hξ hε
    (fun t i j ζ ↦ 0 ≤ evalLdrTensor xP ζ t i j)
    (fun t i j k l ↦ if k ≤ t then -xP.slope t k l i j else 0)
    (fun t i j _ ↦ xP.const t i j)
    fun t i j ↦ forall_congr' fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦
      evalLdrTensor_nonneg_lin_iff xP ζ t i j
  have hnny := exists_dual_ti_iff ξ hξ hε
    (fun t i ζ ↦ 0 ≤ evalLdrScalar yP ζ t i)
    (fun t i k l ↦ if k ≤ t then -yP.slope t k l i else 0)
    (fun t i _ ↦ yP.const t i)
    fun t i ↦ forall_congr' fun _ ↦ forall_congr' fun ζ ↦ imp_congr_right fun _ ↦ by
      rw [evalLdrScalar_def]
      have hlin : ∑ k : Fin T, ∑ l : Fin L, (if k ≤ t then -yP.slope t k l i else 0) * ζ k l =
          -(∑ k : Fin T, ∑ l : Fin L, if k ≤ t then yP.slope t k l i * ζ k l else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
      rw [hlin]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  constructor
  · rintro ⟨ha, hdiag, hrob⟩
    obtain ⟨nuEpi, psiEpi, hEpiNu, hEpiPsi, hEpiEq, hEpiSum⟩ :=
      hepi.mp fun n ζ hζ ↦ (hrob n ζ hζ).2.2
    obtain ⟨nuCap, psiCap, hCapNu, hCapPsi, hCapEq, hCapSum⟩ :=
      hcap.mp fun t i n ζ hζ ↦ (hrob n ζ hζ).1.2.2 t i
    obtain ⟨nuSho, psiSho, hShoNu, hShoPsi, hShoEq, hShoSum⟩ :=
      hsho.mp fun t i n ζ hζ ↦ (hrob n ζ hζ).2.1.1 t i
    obtain ⟨nuEme, psiEme, hEmeNu, hEmePsi, hEmeEq, hEmeSum⟩ :=
      heme.mp fun t i j n ζ hζ ↦ (hrob n ζ hζ).2.1.2.1 t i j
    obtain ⟨nuNnb, psiNnb, hNnbNu, hNnbPsi, hNnbEq, hNnbSum⟩ :=
      hnnb.mp fun t i j n ζ hζ ↦ (hrob n ζ hζ).1.1 t i j
    obtain ⟨nuNnx, psiNnx, hNnxNu, hNnxPsi, hNnxEq, hNnxSum⟩ :=
      hnnx.mp fun t i j n ζ hζ ↦ (hrob n ζ hζ).2.1.2.2.1 t i j
    obtain ⟨nuNny, psiNny, hNnyNu, hNnyPsi, hNnyEq, hNnySum⟩ :=
      hnny.mp fun t i n ζ hζ ↦ (hrob n ζ hζ).2.1.2.2.2 t i
    let duals : SroLdrDualVars L T :=
      ⟨nuEpi, psiEpi, nuCap, psiCap, nuSho, psiSho, nuEme, psiEme,
        nuNnb, psiNnb, nuNnx, psiNnx, nuNny, psiNny⟩
    refine ⟨duals, ⟨fun k l ↦ ⟨hEpiNu k l, hEpiPsi k l⟩,
      fun k l t i ↦ ⟨hCapNu k l t i, hCapPsi k l t i⟩,
      fun k l t i ↦ ⟨hShoNu k l t i, hShoPsi k l t i⟩,
      fun k l t i j ↦ ⟨hEmeNu k l t i j, hEmePsi k l t i j⟩,
      fun k l t i j ↦ ⟨hNnbNu k l t i j, hNnbPsi k l t i j⟩,
      fun k l t i j ↦ ⟨hNnxNu k l t i j, hNnxPsi k l t i j⟩,
      fun k l t i ↦ ⟨hNnyNu k l t i, hNnyPsi k l t i⟩,
      ha, hdiag, hEpiEq,
      fun n t i ↦ le_sub_iff_add_le.mp (hCapSum n t i), hCapEq,
      fun n t i ↦ sub_le_iff_le_add.mpr (hShoSum n t i), hShoEq,
      fun n t i j ↦ by linarith [hEmeSum n t i j], hEmeEq,
      hNnbSum, hNnbEq, hNnxSum, hNnxEq, hNnySum, hNnyEq⟩, hEpiSum⟩
  · rintro ⟨duals, ⟨h0epi, h0cap, h0sho, h0eme, h0nnb, h0nnx, h0nny, ha, hdiag,
      hEpiEq, hCapSum, hCapEq, hShoSum, hShoEq, hEmeSum, hEmeEq, hNnbSum, hNnbEq,
      hNnxSum, hNnxEq, hNnySum, hNnyEq⟩, hEpiSum⟩
    have hepi2 := hepi.mpr ⟨duals.nuEpi, duals.psiEpi,
      fun k l ↦ (h0epi k l).1, fun k l ↦ (h0epi k l).2, hEpiEq, hEpiSum⟩
    have hcap2 := hcap.mpr ⟨duals.nuCap, duals.psiCap,
      fun k l t i ↦ (h0cap k l t i).1, fun k l t i ↦ (h0cap k l t i).2, hCapEq,
      fun n t i ↦ le_sub_iff_add_le.mpr (hCapSum n t i)⟩
    have hsho2 := hsho.mpr ⟨duals.nuSho, duals.psiSho,
      fun k l t i ↦ (h0sho k l t i).1, fun k l t i ↦ (h0sho k l t i).2, hShoEq,
      fun n t i ↦ sub_le_iff_le_add.mp (hShoSum n t i)⟩
    have heme2 := heme.mpr ⟨duals.nuEme, duals.psiEme,
      fun k l t i j ↦ (h0eme k l t i j).1, fun k l t i j ↦ (h0eme k l t i j).2,
      hEmeEq, fun n t i j ↦ by linarith [hEmeSum n t i j]⟩
    have hnnb2 := hnnb.mpr ⟨duals.nuNnb, duals.psiNnb,
      fun k l t i j ↦ (h0nnb k l t i j).1, fun k l t i j ↦ (h0nnb k l t i j).2,
      hNnbEq, hNnbSum⟩
    have hnnx2 := hnnx.mpr ⟨duals.nuNnx, duals.psiNnx,
      fun k l t i j ↦ (h0nnx k l t i j).1, fun k l t i j ↦ (h0nnx k l t i j).2,
      hNnxEq, hNnxSum⟩
    have hnny2 := hnny.mpr ⟨duals.nuNny, duals.psiNny,
      fun k l t i ↦ (h0nny k l t i).1, fun k l t i ↦ (h0nny k l t i).2, hNnyEq, hNnySum⟩
    refine ⟨ha, hdiag, fun n ζ hζ ↦ ?_⟩
    refine ⟨⟨fun t i j ↦ hnnb2 t i j n ζ hζ,
        fun t i ↦ evalLdrTensor_diag_eq_zero hdiag ζ t i,
        fun t i ↦ hcap2 t i n ζ hζ⟩,
      ⟨fun t i ↦ hsho2 t i n ζ hζ,
        fun t i j ↦ heme2 t i j n ζ hζ,
        fun t i j ↦ hnnx2 t i j n ζ hζ,
        fun t i ↦ hnny2 t i n ζ hζ⟩,
      hepi2 n ζ hζ⟩

end LdrLpReformulation

end Papers.arxiv_2509_07387
