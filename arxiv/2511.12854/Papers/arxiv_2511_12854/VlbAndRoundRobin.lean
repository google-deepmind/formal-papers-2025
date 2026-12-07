module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lindermayr, Kirk Pruhs, Andréa W.
   Richa, Tegan Wilson, "Indirect Coflow Scheduling", arXiv:2511.12854,
   https://arxiv.org/abs/2511.12854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2511_12854.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indirect Coflow Scheduling: Valiant Load Balancing and Round-Robin Upper Bound

Formalization of the Valiant Load Balancing (VLB) reduction (Lemma at `main.tex` lines 1243–1255)
and the large-`B` round-robin upper bound (Lemma at `main.tex` lines 973–984) from Section 4 of
Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, and Tegan Wilson,
*Indirect Coflow Scheduling* (`arXiv:2511.12854`).

## Main definitions

- `vlbRouting`: two-phase Valiant Load Balancing routing over `M.append M` derived from any
  feasible uniform routing `f_unif`.
- `roundRobinSchedule`, `roundRobinRouting`: cyclic-permutation direct integral schedule for
  uniform demands `B / n`.

## Main results

- `vlb_reduction`: Lemma at `main.tex` lines 1243–1255, proving `vlbRouting D f_unif` is
  feasible for `D`, supported on `M.append M`, integral, has exact demand satisfaction
  (hence average completion time `≤ 2 * T`), and completes in `[T + 1, 2 * T]`.
- `uniform_large_B_upper`: Lemma at `main.tex` lines 973–984 (upper bound `≤ 2 * B` for `B ≥ n`).
-/

public section

namespace Papers.arxiv_2511_12854

/-! ### Valiant Load Balancing Reduction (`main.tex` lines 1243–1255) -/

/-- Two-phase Valiant Load Balancing (VLB) routing over horizon `T + T` constructed from a
uniform routing `f_unif` of horizon `T` and an arbitrary demand matrix `D`. -/
noncomputable def vlbRouting {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f_unif : TimePath n T → ℝ) : TimePath n (T + T) → ℝ :=
  fun P ↦
    ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src ∧ P₁.concat P₂ = P,
      (D P₁.src P₂.dst / (n : ℝ)) *
        (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
        (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)

/-- Master summation identity for `vlbRouting`: any weighted sum over `TimePath n (T + T)`
reduces to a sum over compatible pairs `(P₁, P₂)` with `P₁.dst = P₂.src`. -/
theorem sum_mul_vlbRouting {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (f_unif : TimePath n T → ℝ) (ψ : TimePath n (T + T) → ℝ) :
    ∑ P : TimePath n (T + T), ψ P * vlbRouting D f_unif P =
      ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
        ψ (P₁.concat P₂) *
          ((D P₁.src P₂.dst / (n : ℝ)) *
            (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
            (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) := by
  let w : TimePath n T → TimePath n T → ℝ := fun P₁ P₂ ↦
    (D P₁.src P₂.dst / (n : ℝ)) *
      (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
      (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)
  change ∑ P : TimePath n (T + T),
      ψ P * ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src ∧ P₁.concat P₂ = P,
        w P₁ P₂ =
    ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src, ψ (P₁.concat P₂) * w P₁ P₂
  simp only [Finset.mul_sum, Finset.sum_filter]
  have hcomm :
      ∑ P : TimePath n (T + T), ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T,
        ψ P * (if P₁.dst = P₂.src ∧ P₁.concat P₂ = P then w P₁ P₂ else 0) =
      ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T, ∑ P : TimePath n (T + T),
        ψ P * (if P₁.dst = P₂.src ∧ P₁.concat P₂ = P then w P₁ P₂ else 0) := by
    calc
      _ = ∑ P₁ : TimePath n T, ∑ P : TimePath n (T + T), ∑ P₂ : TimePath n T,
            ψ P * (if P₁.dst = P₂.src ∧ P₁.concat P₂ = P then w P₁ P₂ else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm]
  apply Finset.sum_congr rfl; intro P₁ _
  apply Finset.sum_congr rfl; intro P₂ _
  by_cases hmid : P₁.dst = P₂.src
  · simp only [hmid, true_and, ↓reduceIte]
    rw [Finset.sum_eq_single (P₁.concat P₂)]
    · simp
    · intro P _ hne; simp [Ne.symm hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [hmid, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Nonnegativity of `vlbRouting` under nonnegative demands and feasible uniform flow. -/
theorem vlbRouting_nonneg {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j)
    {f_unif : TimePath n T → ℝ} (hf : ∀ P, 0 ≤ f_unif P) (P : TimePath n (T + T)) :
    0 ≤ vlbRouting D f_unif P := by
  unfold vlbRouting
  apply Finset.sum_nonneg; intro P₁ _
  apply Finset.sum_nonneg; intro P₂ _
  have hpf1 : 0 ≤ pairFlow f_unif P₁.src P₁.dst := Finset.sum_nonneg fun Q _ ↦ hf Q
  have hpf2 : 0 ≤ pairFlow f_unif P₂.src P₂.dst := Finset.sum_nonneg fun Q _ ↦ hf Q
  exact mul_nonneg (mul_nonneg (div_nonneg (hD _ _) (Nat.cast_nonneg _))
    (div_nonneg (hf P₁) hpf1)) (div_nonneg (hf P₂) hpf2)

/-- Lemma at `main.tex` lines 1243–1255 (Valiant Load Balancing reduction):
given a connection schedule `M` and feasible routing `f_unif` over `M` for uniform demands `B / n`
(`0 < n`, `0 < B`), for any nonnegative demand matrix `D` with `maxRowColSum D ≤ B`,
`vlbRouting D f_unif` is a feasible integral routing supported on `M.append M` (makespan `2 * T`),
satisfies exact demand `pairFlow = D`, and (for `0 < totalDemand D`) has average completion time
in `[T + 1, 2 * T]`. -/
theorem vlb_reduction {n T : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    {M : ConnectionSchedule n T} {f_unif : TimePath n T → ℝ}
    (hf : IsFeasibleRouting (uniformDemand n B) f_unif) (hM : UsesSchedule f_unif M)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ i j, 0 ≤ D i j) (hDB : maxRowColSum D ≤ B) :
    IsFeasibleRouting D (vlbRouting D f_unif) ∧
    UsesSchedule (vlbRouting D f_unif) (M.append M) ∧
    IsIntegral (vlbRouting D f_unif) ∧
    (∀ u v, pairFlow (vlbRouting D f_unif) u v = D u v) ∧
    (0 < totalDemand D →
      ((T + 1 : ℕ) : ℝ) ≤ avgCompletionTime D (vlbRouting D f_unif) ∧
      avgCompletionTime D (vlbRouting D f_unif) ≤ ((T + T : ℕ) : ℝ)) := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpf_pos : ∀ u v, 0 < pairFlow f_unif u v := fun u v ↦
    lt_of_lt_of_le (div_pos hB hn_real)
      (by simpa only [uniformDemand_apply] using hf.demand_sat u v)
  have hnorm_sum : ∀ u v,
      ∑ P : TimePath n T with P.src = u ∧ P.dst = v,
        f_unif P / pairFlow f_unif u v = 1 := by
    intro u v
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (hpf_pos u v))
  have hnonneg : ∀ P, 0 ≤ vlbRouting D f_unif P := vlbRouting_nonneg hD hf.nonneg
  -- Step 1: Schedule support on M.append M.
  have huses : UsesSchedule (vlbRouting D f_unif) (M.append M) := by
    intro P hPpos s a b hab
    have hex : ∃ P₁ : TimePath n T, ∃ P₂ : TimePath n T,
        P₁.dst = P₂.src ∧ P₁.concat P₂ = P ∧ 0 < f_unif P₁ ∧ 0 < f_unif P₂ := by
      by_contra hno
      push Not at hno
      have h0 : vlbRouting D f_unif P = 0 := by
        unfold vlbRouting
        apply Finset.sum_eq_zero; intro P₁ _
        apply Finset.sum_eq_zero; intro P₂ hP₂
        rw [Finset.mem_filter] at hP₂
        rcases hP₂.2 with ⟨hmid, hcat⟩
        by_cases hp1 : f_unif P₁ = 0
        · simp [hp1]
        · have hpos1 : 0 < f_unif P₁ := lt_of_le_of_ne (hf.nonneg P₁) (Ne.symm hp1)
          have hle0 := hno P₁ P₂ hmid hcat hpos1
          have hp2 : f_unif P₂ = 0 := le_antisymm hle0 (hf.nonneg P₂)
          simp [hp2]
      linarith
    rcases hex with ⟨P₁, P₂, hmid, rfl, hp1, hp2⟩
    by_cases hs : s.val < T
    · let s₁ : Fin T := ⟨s.val, hs⟩
      have hseq : s = Fin.castAdd T s₁ := Fin.ext rfl
      rw [hseq, ConnectionSchedule.append_castAdd]
      rw [hseq, TimePath.concat_usesPhysEdge_left] at hab
      exact hM P₁ hp1 s₁ a b hab
    · let s₂ : Fin T := ⟨s.val - T, by omega⟩
      have hseq : s = Fin.natAdd T s₂ := Fin.ext (by dsimp [s₂]; omega)
      rw [hseq, ConnectionSchedule.append_natAdd]
      rw [hseq, TimePath.concat_usesPhysEdge_right P₁ P₂ hmid] at hab
      exact hM P₂ hp2 s₂ a b hab
  -- Step 2: Exact demand satisfaction.
  have hpair : ∀ u v, pairFlow (vlbRouting D f_unif) u v = D u v := by
    intro u v
    have h1 := sum_mul_vlbRouting D f_unif (fun P ↦ if P.src = u ∧ P.dst = v then (1 : ℝ) else 0)
    have hlhs : pairFlow (vlbRouting D f_unif) u v =
        ∑ P : TimePath n (T + T),
          (if P.src = u ∧ P.dst = v then (1 : ℝ) else 0) * vlbRouting D f_unif P := by
      rw [pairFlow_eq_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro P _
      split_ifs <;> ring
    rw [hlhs, h1]
    simp only [TimePath.concat_src, TimePath.concat_dst]
    have hfilt :
        ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
          (if P₁.src = u ∧ P₂.dst = v then (1 : ℝ) else 0) *
            ((D P₁.src P₂.dst / (n : ℝ)) *
              (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
              (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) =
        ∑ w : Fin n,
          (D u v / (n : ℝ)) *
            (∑ P₁ : TimePath n T with P₁.src = u ∧ P₁.dst = w,
              f_unif P₁ / pairFlow f_unif u w) *
            (∑ P₂ : TimePath n T with P₂.src = w ∧ P₂.dst = v,
              f_unif P₂ / pairFlow f_unif w v) := by
      trans ∑ w : Fin n,
          ∑ P₁ : TimePath n T with P₁.src = u ∧ P₁.dst = w,
            ∑ P₂ : TimePath n T with P₂.src = w ∧ P₂.dst = v,
              (D u v / (n : ℝ)) *
                (f_unif P₁ / pairFlow f_unif u w) *
                (f_unif P₂ / pairFlow f_unif w v)
      · symm
        calc
          ∑ w : Fin n,
              ∑ P₁ : TimePath n T with P₁.src = u ∧ P₁.dst = w,
                ∑ P₂ : TimePath n T with P₂.src = w ∧ P₂.dst = v,
                  (D u v / (n : ℝ)) * (f_unif P₁ / pairFlow f_unif u w) *
                    (f_unif P₂ / pairFlow f_unif w v)
            = ∑ w : Fin n,
                ∑ P₁ ∈ (Finset.univ.filter fun P₁ : TimePath n T ↦ P₁.src = u).filter
                    (fun P₁ ↦ P₁.dst = w),
                  ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
                    (if P₁.src = u ∧ P₂.dst = v then (1 : ℝ) else 0) *
                      ((D P₁.src P₂.dst / (n : ℝ)) *
                        (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                        (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) := by
              apply Finset.sum_congr rfl; intro w _
              apply Finset.sum_congr
              · ext P₁; simp
              · intro P₁ hP₁
                rw [Finset.mem_filter, Finset.mem_filter] at hP₁
                rcases hP₁ with ⟨⟨_, hu⟩, hw⟩
                rw [Finset.sum_filter, Finset.sum_filter]
                apply Finset.sum_congr rfl; intro P₂ _
                by_cases hsrc : P₂.src = w <;> by_cases hdst : P₂.dst = v
                · simp [hu, hw, hsrc, hdst]
                · simp [hu, hw, hsrc, hdst]
                · simp [hw, hsrc, hdst, Ne.symm hsrc]
                · simp [hw, hsrc, hdst, Ne.symm hsrc]
          _ = ∑ P₁ : TimePath n T with P₁.src = u,
                ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
                  (if P₁.src = u ∧ P₂.dst = v then (1 : ℝ) else 0) *
                    ((D P₁.src P₂.dst / (n : ℝ)) *
                      (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                      (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) := by
              rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
          _ = ∑ P₁ : TimePath n T,
                ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
                  (if P₁.src = u ∧ P₂.dst = v then (1 : ℝ) else 0) *
                    ((D P₁.src P₂.dst / (n : ℝ)) *
                      (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                      (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro P₁ _ hnot
              have hne : P₁.src ≠ u := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              apply Finset.sum_eq_zero; intro P₂ _
              simp [hne]
      · apply Finset.sum_congr rfl; intro w _
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    rw [hfilt]
    simp only [hnorm_sum, mul_one, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (ne_of_gt hn_real)
  -- Step 3: Physical edge capacity ≤ 1 on both halves.
  have hcap : ∀ s a b, physEdgeFlow (vlbRouting D f_unif) s a b ≤ 1 := by
    intro s a b
    have h1 := sum_mul_vlbRouting D f_unif
      (fun P ↦ if P.usesPhysEdge s a b then (1 : ℝ) else 0)
    have hlhs : physEdgeFlow (vlbRouting D f_unif) s a b =
        ∑ P : TimePath n (T + T),
          (if P.usesPhysEdge s a b then (1 : ℝ) else 0) * vlbRouting D f_unif P := by
      rw [physEdgeFlow_eq_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro P _
      split_ifs <;> ring
    rw [hlhs, h1]
    by_cases hs : s.val < T
    · let s₁ : Fin T := ⟨s.val, hs⟩
      have hseq : s = Fin.castAdd T s₁ := Fin.ext rfl
      have hrew :
          ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
            (if (P₁.concat P₂).usesPhysEdge s a b then (1 : ℝ) else 0) *
              ((D P₁.src P₂.dst / (n : ℝ)) *
                (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) =
          ∑ P₁ : TimePath n T with P₁.usesPhysEdge s₁ a b,
            (rowSum D P₁.src / (n : ℝ)) * (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro P₁ _
        have hP₁ : ∀ P₂ : TimePath n T,
            (P₁.concat P₂).usesPhysEdge s a b ↔ P₁.usesPhysEdge s₁ a b := by
          intro P₂
          rw [hseq, TimePath.concat_usesPhysEdge_left]
        by_cases he : P₁.usesPhysEdge s₁ a b
        · simp only [he, ↓reduceIte]
          have hinner :
              ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
                (if (P₁.concat P₂).usesPhysEdge s a b then (1 : ℝ) else 0) *
                  ((D P₁.src P₂.dst / (n : ℝ)) *
                    (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                    (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) =
              ∑ v : Fin n,
                (D P₁.src v / (n : ℝ)) * (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                  ∑ P₂ : TimePath n T with P₂.src = P₁.dst ∧ P₂.dst = v,
                    f_unif P₂ / pairFlow f_unif P₁.dst v := by
            rw [← Finset.sum_fiberwise_of_maps_to
              (s := Finset.univ.filter fun P₂ : TimePath n T ↦ P₁.dst = P₂.src)
              (t := (Finset.univ : Finset (Fin n)))
              (g := TimePath.dst) (fun _ _ ↦ Finset.mem_univ _)]
            apply Finset.sum_congr rfl; intro v _
            rw [Finset.mul_sum]
            apply Finset.sum_congr
            · ext P₂; simp [eq_comm]
            · intro P₂ hP₂
              rw [Finset.mem_filter] at hP₂
              have huse : (P₁.concat P₂).usesPhysEdge s a b := (hP₁ P₂).mpr he
              simp only [huse, ↓reduceIte, one_mul, hP₂.2.1, hP₂.2.2]
          rw [hinner]
          simp only [hnorm_sum, mul_one, ← Finset.sum_mul, ← Finset.sum_div, rowSum_eq_sum]
        · simp only [he, ↓reduceIte]
          apply Finset.sum_eq_zero; intro P₂ _
          have hnot : ¬ (P₁.concat P₂).usesPhysEdge s a b := fun h ↦ he ((hP₁ P₂).mp h)
          simp only [hnot, ↓reduceIte, zero_mul]
      rw [hrew]
      calc
        ∑ P₁ : TimePath n T with P₁.usesPhysEdge s₁ a b,
            (rowSum D P₁.src / (n : ℝ)) * (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst)
          ≤ ∑ P₁ : TimePath n T with P₁.usesPhysEdge s₁ a b, f_unif P₁ := by
            apply Finset.sum_le_sum; intro P₁ _
            have hrow_le : rowSum D P₁.src / (n : ℝ) ≤ pairFlow f_unif P₁.src P₁.dst :=
              le_trans (div_le_div_of_nonneg_right
                (le_trans (rowSum_le_maxRowColSum D P₁.src) hDB) (le_of_lt hn_real))
                (by simpa only [uniformDemand_apply] using hf.demand_sat P₁.src P₁.dst)
            have hfrac_le : (rowSum D P₁.src / (n : ℝ)) / pairFlow f_unif P₁.src P₁.dst ≤ 1 :=
              (div_le_one (hpf_pos _ _)).mpr hrow_le
            have heq : (rowSum D P₁.src / (n : ℝ)) * (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) =
                ((rowSum D P₁.src / (n : ℝ)) / pairFlow f_unif P₁.src P₁.dst) * f_unif P₁ := by
              ring
            rw [heq]
            nlinarith [hf.nonneg P₁]
        _ = physEdgeFlow f_unif s₁ a b := rfl
        _ ≤ 1 := hf.physEdgeFlow_le_one s₁ a b
    · let s₂ : Fin T := ⟨s.val - T, by omega⟩
      have hseq : s = Fin.natAdd T s₂ := Fin.ext (by dsimp [s₂]; omega)
      have hrew :
          ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
            (if (P₁.concat P₂).usesPhysEdge s a b then (1 : ℝ) else 0) *
              ((D P₁.src P₂.dst / (n : ℝ)) *
                (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) =
          ∑ P₂ : TimePath n T with P₂.usesPhysEdge s₂ a b,
            (colSum D P₂.dst / (n : ℝ)) * (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst) := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro P₂ _
        by_cases he : P₂.usesPhysEdge s₂ a b
        · simp only [he, ↓reduceIte]
          have hinner :
              ∑ P₁ : TimePath n T,
                (if P₁.dst = P₂.src then
                  (if (P₁.concat P₂).usesPhysEdge s a b then (1 : ℝ) else 0) *
                    ((D P₁.src P₂.dst / (n : ℝ)) *
                      (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
                      (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst))
                else 0) =
              ∑ u : Fin n,
                (D u P₂.dst / (n : ℝ)) * (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst) *
                  ∑ P₁ : TimePath n T with P₁.src = u ∧ P₁.dst = P₂.src,
                    f_unif P₁ / pairFlow f_unif u P₂.src := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_fiberwise_of_maps_to
              (s := Finset.univ.filter fun P₁ : TimePath n T ↦ P₁.dst = P₂.src)
              (t := (Finset.univ : Finset (Fin n)))
              (g := TimePath.src) (fun _ _ ↦ Finset.mem_univ _)]
            apply Finset.sum_congr rfl; intro u _
            rw [Finset.mul_sum]
            apply Finset.sum_congr
            · ext P₁; simp [and_comm]
            · intro P₁ hP₁
              rw [Finset.mem_filter] at hP₁
              have huse : (P₁.concat P₂).usesPhysEdge s a b := by
                rw [hseq, TimePath.concat_usesPhysEdge_right P₁ P₂ hP₁.2.2]
                exact he
              simp only [huse, ↓reduceIte, one_mul, hP₁.2.1, hP₁.2.2]
              ring
          rw [hinner]
          simp only [hnorm_sum, mul_one, ← Finset.sum_mul, ← Finset.sum_div, colSum_eq_sum]
        · simp only [he, ↓reduceIte]
          apply Finset.sum_eq_zero; intro P₁ _
          by_cases hmid : P₁.dst = P₂.src
          · have hnot : ¬ (P₁.concat P₂).usesPhysEdge s a b := by
              rw [hseq, TimePath.concat_usesPhysEdge_right P₁ P₂ hmid]
              exact he
            simp only [hmid, hnot, ↓reduceIte, zero_mul]
          · simp only [hmid, ↓reduceIte]
      rw [hrew]
      calc
        ∑ P₂ : TimePath n T with P₂.usesPhysEdge s₂ a b,
            (colSum D P₂.dst / (n : ℝ)) * (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)
          ≤ ∑ P₂ : TimePath n T with P₂.usesPhysEdge s₂ a b, f_unif P₂ := by
            apply Finset.sum_le_sum; intro P₂ _
            have hcol_le : colSum D P₂.dst / (n : ℝ) ≤ pairFlow f_unif P₂.src P₂.dst :=
              le_trans (div_le_div_of_nonneg_right
                (le_trans (colSum_le_maxRowColSum D P₂.dst) hDB) (le_of_lt hn_real))
                (by simpa only [uniformDemand_apply] using hf.demand_sat P₂.src P₂.dst)
            have hfrac_le : (colSum D P₂.dst / (n : ℝ)) / pairFlow f_unif P₂.src P₂.dst ≤ 1 :=
              (div_le_one (hpf_pos _ _)).mpr hcol_le
            have heq : (colSum D P₂.dst / (n : ℝ)) * (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst) =
                ((colSum D P₂.dst / (n : ℝ)) / pairFlow f_unif P₂.src P₂.dst) * f_unif P₂ := by
              ring
            rw [heq]
            nlinarith [hf.nonneg P₂]
        _ = physEdgeFlow f_unif s₂ a b := rfl
        _ ≤ 1 := hf.physEdgeFlow_le_one s₂ a b
  have hfeas : IsFeasibleRouting D (vlbRouting D f_unif) :=
    ⟨hnonneg,
     outPhysFlow_le_one_of_usesSchedule hnonneg huses hcap,
     inPhysFlow_le_one_of_usesSchedule hnonneg huses hcap,
     fun u v ↦ le_of_eq (hpair u v).symm⟩
  refine ⟨hfeas, huses, isIntegral_of_usesSchedule hnonneg huses, hpair, ?_⟩
  intro hDpos
  refine ⟨?_, avgCompletionTime_le_makespan_of_exact hnonneg hpair hDpos⟩
  -- Every concatenated path has completionTime = T + P₂.completionTime ≥ T + 1.
  rw [avgCompletionTime_eq_div, le_div_iff₀ hDpos]
  rw [totalCompletionTime_eq_sum, sum_mul_vlbRouting]
  have hge :
      ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
        ((T + 1 : ℕ) : ℝ) *
          ((D P₁.src P₂.dst / (n : ℝ)) *
            (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
            (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) ≤
      ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
        ((P₁.concat P₂).completionTime : ℝ) *
          ((D P₁.src P₂.dst / (n : ℝ)) *
            (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
            (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) := by
    apply Finset.sum_le_sum; intro P₁ _
    apply Finset.sum_le_sum; intro P₂ _
    have hcomp : T + 1 ≤ (P₁.concat P₂).completionTime := by
      rw [TimePath.concat_completionTime]
      have := P₂.one_le_completionTime
      omega
    have hw_nn : 0 ≤ (D P₁.src P₂.dst / (n : ℝ)) *
        (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
        (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst) :=
      mul_nonneg (mul_nonneg (div_nonneg (hD _ _) (le_of_lt hn_real))
        (div_nonneg (hf.nonneg P₁) (le_of_lt (hpf_pos _ _))))
        (div_nonneg (hf.nonneg P₂) (le_of_lt (hpf_pos _ _)))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcomp) hw_nn
  have hsum_one :
      ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
        (1 : ℝ) * ((D P₁.src P₂.dst / (n : ℝ)) *
          (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
          (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) =
      totalDemand D := by
    rw [← sum_mul_vlbRouting D f_unif (fun _ ↦ (1 : ℝ))]
    simp only [one_mul, ← sum_pairFlow_eq_sum, hpair, totalDemand_eq_sum]
  have hlhs_eq :
      ∑ P₁ : TimePath n T, ∑ P₂ : TimePath n T with P₁.dst = P₂.src,
        ((T + 1 : ℕ) : ℝ) *
          ((D P₁.src P₂.dst / (n : ℝ)) *
            (f_unif P₁ / pairFlow f_unif P₁.src P₁.dst) *
            (f_unif P₂ / pairFlow f_unif P₂.src P₂.dst)) =
      ((T + 1 : ℕ) : ℝ) * totalDemand D := by
    rw [← hsum_one, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro P₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro P₂ _
    ring
  linarith

/-- Early-visit lower bound for concatenated paths: if `P₁` never visits `v` at any step
`k ∈ {1, …, P₁.completionTime}` and `P₁.dst ≠ v`, then `T₁ < (P₁.concat P₂).earliestVisit v`. -/
theorem TimePath.concat_lt_earliestVisit {n T₁ T₂ : ℕ}
    (P₁ : TimePath n T₁) (P₂ : TimePath n T₂) (v : Fin n)
    (hno : ∀ k : ℕ, 1 ≤ k → (hk : k ≤ P₁.completionTime) → P₁.nodeAt k hk ≠ v)
    (hdst : P₁.dst ≠ v) :
    T₁ < (P₁.concat P₂).earliestVisit v := by
  have ht : T₁ < (P₁.concat P₂).completionTime := by
    rw [TimePath.concat_completionTime]
    have := P₂.one_le_completionTime
    omega
  refine TimePath.lt_earliestVisit_of_not_visited (P₁.concat P₂) v T₁ ht ?_
  intro k hk1 hkT
  rw [TimePath.concat_nodeAt_le P₁ P₂ k hkT]
  split_ifs with hk₁
  · exact hno k hk1 hk₁
  · exact hdst

/-! ### Round-Robin Direct Integral Schedule for `B ≥ n` (`main.tex` lines 973–984) -/

/-- Cyclic shift permutation `u ↦ (u + sh) mod n`. -/
private def cyclicPerm (n sh : ℕ) : Equiv.Perm (Fin n) where
  toFun u := ⟨(u.val + sh) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le u.val) u.isLt)⟩
  invFun v := ⟨(v.val + (n - sh % n)) % n,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le v.val) v.isLt)⟩
  left_inv u := by
    apply Fin.ext
    dsimp only
    have hu := u.isLt
    have hmod : sh % n < n := Nat.mod_lt sh (Nat.lt_of_le_of_lt (Nat.zero_le u.val) hu)
    have h1 : ((u.val + sh) % n + (n - sh % n)) % n = (u.val + sh + (n - sh % n)) % n := by
      rw [Nat.mod_add_mod]
    rw [h1]
    have h2 : u.val + sh + (n - sh % n) = u.val + (sh / n + 1) * n := by
      have hdm : n * (sh / n) + sh % n = sh := Nat.div_add_mod sh n
      have hmul : (sh / n + 1) * n = n * (sh / n) + n := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  right_inv v := by
    apply Fin.ext
    dsimp only
    have hv := v.isLt
    have hmod : sh % n < n := Nat.mod_lt sh (Nat.lt_of_le_of_lt (Nat.zero_le v.val) hv)
    have h1 : ((v.val + (n - sh % n)) % n + sh) % n = (v.val + (n - sh % n) + sh) % n := by
      rw [Nat.mod_add_mod]
    rw [h1]
    have h2 : v.val + (n - sh % n) + sh = v.val + (sh / n + 1) * n := by
      have hdm : n * (sh / n) + sh % n = sh := Nat.div_add_mod sh n
      have hmul : (sh / n + 1) * n = n * (sh / n) + n := by ring
      omega
    rw [h2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- Round-robin connection schedule of length `m * (n - 1)` repeating all `n - 1` nontrivial
cyclic shifts `m` times (`main.tex` line 981). -/
def roundRobinSchedule (n m : ℕ) : ConnectionSchedule n (m * (n - 1)) :=
  fun s ↦ StepMatching.ofPerm (cyclicPerm n (s.val % (n - 1) + 1))

/-- Makespan of the round-robin routing for uniform demands `B / n`. -/
@[expose] noncomputable def roundRobinMakespan (n : ℕ) (B : ℝ) : ℕ :=
  Nat.ceil (B / (n : ℝ)) * (n - 1)

/-- Round-robin direct integral routing for uniform demands `B / n` (`2 ≤ n`, `0 < B`). -/
noncomputable def roundRobinRouting (n : ℕ) (B : ℝ) (hn : 2 ≤ n) (hB : 0 < B) :
    TimePath n (roundRobinMakespan n B) → ℝ :=
  let m := Nat.ceil (B / (n : ℝ))
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hB (Nat.cast_pos.mpr (by omega)))
  have hT_pos : 0 < roundRobinMakespan n B := Nat.mul_pos hm_pos (by omega)
  fun P ↦
    (∑ i : Fin n, if P = TimePath.virtualOne hT_pos i then B / (n : ℝ) else 0) +
    ∑ s : Fin (roundRobinMakespan n B), ∑ u : Fin n,
      if P = TimePath.directHop s u (cyclicPerm n (s.val % (n - 1) + 1) u) then
        (B / (n : ℝ)) / (m : ℝ)
      else 0

/-- Lemma at `main.tex` lines 973–984 (upper bound part):
for `2 ≤ n` and `n ≤ B`, the round-robin direct integral routing is feasible for uniform demands
`B / n`, supported on `roundRobinSchedule`, integral, direct, satisfies exact demands, and achieves
makespan and average completion time at most `2 * B`. -/
theorem uniform_large_B_upper {n : ℕ} (hn : 2 ≤ n) {B : ℝ} (hBn : (n : ℝ) ≤ B) :
    have hB : 0 < B := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hBn
    let T := roundRobinMakespan n B
    let f := roundRobinRouting n B hn hB
    IsFeasibleRouting (uniformDemand n B) f ∧
    UsesSchedule f (roundRobinSchedule n (Nat.ceil (B / (n : ℝ)))) ∧
    IsIntegral f ∧
    IsDirect f ∧
    (∀ u v, pairFlow f u v = B / (n : ℝ)) ∧
    (T : ℝ) ≤ 2 * B ∧
    avgCompletionTime (uniformDemand n B) f ≤ 2 * B := by
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hB : 0 < B := lt_of_lt_of_le hn_real hBn
  set m := Nat.ceil (B / (n : ℝ))
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hB hn_real)
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hT_pos : 0 < roundRobinMakespan n B := Nat.mul_pos hm_pos (by omega)
  let M := roundRobinSchedule n m
  let f := roundRobinRouting n B hn hB
  have hperm_ne : ∀ (s : Fin (roundRobinMakespan n B)) (u : Fin n),
      cyclicPerm n (s.val % (n - 1) + 1) u ≠ u := by
    intro s u heq
    have hval := congrArg Fin.val heq
    dsimp [cyclicPerm] at hval
    have hsh_lt : s.val % (n - 1) + 1 < n := by
      have := Nat.mod_lt s.val (by omega : 0 < n - 1)
      omega
    have hu := u.isLt
    by_cases hsum : u.val + (s.val % (n - 1) + 1) < n
    · rw [Nat.mod_eq_of_lt hsum] at hval
      omega
    · have hlt2 : u.val + (s.val % (n - 1) + 1) - n < n := by omega
      have hmod : (u.val + (s.val % (n - 1) + 1)) % n = u.val + (s.val % (n - 1) + 1) - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod] at hval
      omega
  have hnonneg : ∀ P, 0 ≤ f P := by
    intro P
    dsimp only [f, roundRobinRouting]
    apply add_nonneg
    · apply Finset.sum_nonneg; intro i _; split_ifs <;> positivity
    · apply Finset.sum_nonneg; intro s _
      apply Finset.sum_nonneg; intro u _; split_ifs <;> positivity
  have huses : UsesSchedule f M := by
    intro P hPpos s a b hab
    have hex : ∃ s' u', P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') := by
      by_contra hno
      push Not at hno
      have h0 : f P = 0 := by
        dsimp only [f, roundRobinRouting]
        have h1 : ∑ i : Fin n,
            (if P = TimePath.virtualOne hT_pos i then B / (n : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hne : P ≠ TimePath.virtualOne hT_pos i := by
            intro heq; subst heq
            exact TimePath.virtualOne_not_usesPhysEdge hT_pos i s a b hab
          simp only [hne, ↓reduceIte]
        have h2 : ∑ s' : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
            (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro s' _
          apply Finset.sum_eq_zero; intro u' _
          simp only [hno s' u', ↓reduceIte]
        linarith
      linarith
    rcases hex with ⟨s', u', rfl⟩
    rw [TimePath.directHop_usesPhysEdge_iff] at hab
    rcases hab with ⟨_, rfl, rfl, rfl⟩
    exact StepMatching.ofPerm_outEdge_of_ne _ (hperm_ne s a)
  have hdir : IsDirect f := by
    intro P hPpos
    by_contra hgt
    have h0 : f P = 0 := by
      dsimp only [f, roundRobinRouting]
      have h1 : ∑ i : Fin n, (if P = TimePath.virtualOne hT_pos i then B / (n : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        have hne : P ≠ TimePath.virtualOne hT_pos i := by intro heq; subst heq; simp at hgt
        simp only [hne, ↓reduceIte]
      have h2 : ∑ s' : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
          (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
            (B / (n : ℝ)) / (m : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro s' _
        apply Finset.sum_eq_zero; intro u' _
        have hne : P ≠ TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') := by
          intro heq; subst heq
          exact hgt (TimePath.directHop_physEdgeCount_le_one _ _ _)
        simp only [hne, ↓reduceIte]
      linarith
    linarith
  have hcap : ∀ s a b, physEdgeFlow f s a b ≤ 1 := by
    intro s a b
    simp only [physEdgeFlow_eq_sum, f, roundRobinRouting, Finset.sum_add_distrib]
    have hv : ∑ P : TimePath n (roundRobinMakespan n B) with P.usesPhysEdge s a b,
        ∑ i : Fin n, (if P = TimePath.virtualOne hT_pos i then B / (n : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro P hP
      rw [Finset.mem_filter] at hP
      apply Finset.sum_eq_zero; intro i _
      have hne : P ≠ TimePath.virtualOne hT_pos i := by
        intro heq; subst heq
        exact TimePath.virtualOne_not_usesPhysEdge hT_pos i s a b hP.2
      simp only [hne, ↓reduceIte]
    rw [hv, zero_add]
    have hswap :
        ∑ P : TimePath n (roundRobinMakespan n B) with P.usesPhysEdge s a b,
          ∑ s' : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
            (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) =
        ∑ s' : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
          ∑ P : TimePath n (roundRobinMakespan n B) with P.usesPhysEdge s a b,
            (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) := by
      calc
        _ = ∑ s' : Fin (roundRobinMakespan n B),
              ∑ P : TimePath n (roundRobinMakespan n B) with P.usesPhysEdge s a b,
                ∑ u' : Fin n,
                  (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
                    (B / (n : ℝ)) / (m : ℝ) else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hle_single :
        ∑ s' : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
          ∑ P : TimePath n (roundRobinMakespan n B) with P.usesPhysEdge s a b,
            (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) ≤
        (B / (n : ℝ)) / (m : ℝ) := by
      have hinner : ∀ s' u',
          ∑ P : TimePath n (roundRobinMakespan n B) with P.usesPhysEdge s a b,
            (if P = TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) =
          if s' = s ∧ u' = a ∧ cyclicPerm n (s'.val % (n - 1) + 1) u' = b then
            (B / (n : ℝ)) / (m : ℝ) else 0 := by
        intro s' u'
        by_cases hc : s' = s ∧ u' = a ∧ cyclicPerm n (s'.val % (n - 1) + 1) u' = b
        · rcases hc with ⟨rfl, rfl, hb⟩
          simp only [hb, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (TimePath.directHop s' u' b)]
          · simp
          · intro P _ hne; simp [hne]
          · intro hnot
            exfalso; apply hnot
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, (TimePath.directHop_usesPhysEdge_iff _ _ _ _ _ _).mpr
              ⟨?_, rfl, rfl, rfl⟩⟩
            exact Ne.symm (hb ▸ hperm_ne s' u')
        · simp only [hc, ↓reduceIte]
          apply Finset.sum_eq_zero; intro P hP
          rw [Finset.mem_filter] at hP
          have hne : P ≠ TimePath.directHop s' u' (cyclicPerm n (s'.val % (n - 1) + 1) u') := by
            intro heq; subst heq
            rw [TimePath.directHop_usesPhysEdge_iff] at hP
            rcases hP.2 with ⟨_, hs, ha, hb⟩
            exact hc ⟨hs.symm, ha.symm, hb.symm⟩
          simp only [hne, ↓reduceIte]
      simp only [hinner]
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single a]
        · split_ifs
          · exact le_rfl
          · exact div_nonneg (div_nonneg (le_of_lt hB) (le_of_lt hn_real)) (le_of_lt hm_real_pos)
        · intro u' _ hua; simp [hua]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro s' _ hss
        apply Finset.sum_eq_zero; intro u' _; simp [hss]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hdiv_le : (B / (n : ℝ)) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_real_pos).mpr (Nat.le_ceil _)
    linarith
  have hpair : ∀ u v, pairFlow f u v = B / (n : ℝ) := by
    intro u v
    simp only [pairFlow_eq_sum, f, roundRobinRouting, Finset.sum_add_distrib]
    by_cases huv : u = v
    · subst huv
      have hv : ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = u,
          ∑ i : Fin n, (if P = TimePath.virtualOne hT_pos i then B / (n : ℝ) else 0) =
          B / (n : ℝ) := by
        rw [Finset.sum_comm, Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single (TimePath.virtualOne hT_pos u)]
          · simp
          · intro P _ hne; simp [hne]
          · intro h
            exact False.elim (h (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, TimePath.virtualOne_src hT_pos u,
                TimePath.virtualOne_dst hT_pos u⟩))
        · intro i _ hiu
          apply Finset.sum_eq_zero; intro P hP
          rw [Finset.mem_filter] at hP
          have hne : P ≠ TimePath.virtualOne hT_pos i := by
            intro heq; subst heq
            exact hiu ((TimePath.virtualOne_src hT_pos i).symm.trans hP.2.1)
          simp only [hne, ↓reduceIte]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hd : ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = u,
          ∑ s : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
            (if P = TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro P hP
        rw [Finset.mem_filter] at hP
        apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro u' _
        have hne : P ≠ TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') := by
          intro heq; subst heq
          simp only [TimePath.directHop_src, TimePath.directHop_dst] at hP
          exact hperm_ne s u' (hP.2.2.trans hP.2.1.symm)
        simp only [hne, ↓reduceIte]
      rw [hv, hd, add_zero]
    · have hv : ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = v,
          ∑ i : Fin n, (if P = TimePath.virtualOne hT_pos i then B / (n : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro P hP
        rw [Finset.mem_filter] at hP
        apply Finset.sum_eq_zero; intro i _
        have hne : P ≠ TimePath.virtualOne hT_pos i := by
          intro heq; subst heq
          have h1 : i = u := (TimePath.virtualOne_src hT_pos i).symm.trans hP.2.1
          have h2 : i = v := (TimePath.virtualOne_dst hT_pos i).symm.trans hP.2.2
          exact huv (h1.symm.trans h2)
        simp only [hne, ↓reduceIte]
      rw [hv, zero_add]
      have hswap :
          ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = v,
            ∑ s : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
              (if P = TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') then
                (B / (n : ℝ)) / (m : ℝ) else 0) =
          ∑ s : Fin (roundRobinMakespan n B), ∑ u' : Fin n,
            ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = v,
              (if P = TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') then
                (B / (n : ℝ)) / (m : ℝ) else 0) := by
        calc
          _ = ∑ s : Fin (roundRobinMakespan n B),
                ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = v,
                  ∑ u' : Fin n,
                    (if P = TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') then
                      (B / (n : ℝ)) / (m : ℝ) else 0) := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      have hinner : ∀ s u',
          ∑ P : TimePath n (roundRobinMakespan n B) with P.src = u ∧ P.dst = v,
            (if P = TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') then
              (B / (n : ℝ)) / (m : ℝ) else 0) =
          if u' = u ∧ cyclicPerm n (s.val % (n - 1) + 1) u' = v then
            (B / (n : ℝ)) / (m : ℝ) else 0 := by
        intro s u'
        by_cases hc : u' = u ∧ cyclicPerm n (s.val % (n - 1) + 1) u' = v
        · rcases hc with ⟨rfl, hv'⟩
          simp only [hv', and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (TimePath.directHop s u' v)]
          · simp
          · intro P _ hne; simp [hne]
          · intro hnot
            exfalso; apply hnot
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, TimePath.directHop_src _ _ _, TimePath.directHop_dst _ _ _⟩
        · simp only [hc, ↓reduceIte]
          apply Finset.sum_eq_zero; intro P hP
          rw [Finset.mem_filter] at hP
          have hne : P ≠ TimePath.directHop s u' (cyclicPerm n (s.val % (n - 1) + 1) u') := by
            intro heq; subst heq
            simp only [TimePath.directHop_src, TimePath.directHop_dst] at hP
            exact hc ⟨hP.2.1, hP.2.2⟩
          simp only [hne, ↓reduceIte]
      simp only [hinner]
      have hu_elim : ∀ s : Fin (roundRobinMakespan n B),
          ∑ u' : Fin n, (if u' = u ∧ cyclicPerm n (s.val % (n - 1) + 1) u' = v then
            (B / (n : ℝ)) / (m : ℝ) else 0) =
          if cyclicPerm n (s.val % (n - 1) + 1) u = v then (B / (n : ℝ)) / (m : ℝ) else 0 := by
        intro s
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hu'; simp [hu']
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp only [hu_elim, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      -- Exactly m steps s have cyclicPerm (s % (n-1) + 1) u = v.
      let sh : ℕ := (v.val + n - u.val) % n
      have hsh_pos : 1 ≤ sh := by
        dsimp only [sh]
        have hu := u.isLt; have hv' := v.isLt
        have hne_val : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
        by_cases hlt : u.val < v.val
        · have heq : (v.val + n - u.val) % n = v.val - u.val := by
            rw [show v.val + n - u.val = (v.val - u.val) + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have heq : (v.val + n - u.val) % n = v.val + n - u.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
      have hsh_lt : sh < n := Nat.mod_lt _ hn_pos
      have hcond_iff : ∀ s : Fin (roundRobinMakespan n B),
          cyclicPerm n (s.val % (n - 1) + 1) u = v ↔ s.val % (n - 1) = sh - 1 := by
        intro s
        have hlt_s : s.val % (n - 1) + 1 < n := by
          have := Nat.mod_lt s.val (by omega : 0 < n - 1); omega
        have hu := u.isLt; have hv' := v.isLt
        constructor
        · intro heq
          have hval := congrArg Fin.val heq
          dsimp [cyclicPerm] at hval
          have hsh_eq : s.val % (n - 1) + 1 = sh := by
            dsimp only [sh]
            have hmod : (u.val + (s.val % (n - 1) + 1) + n - u.val) % n =
                (v.val + n - u.val) % n := by
              have h1 : (u.val + (s.val % (n - 1) + 1)) % n + (n - u.val) =
                  v.val + (n - u.val) := by rw [hval]
              have h2 : ((u.val + (s.val % (n - 1) + 1)) % n + (n - u.val)) % n =
                  (u.val + (s.val % (n - 1) + 1) + (n - u.val)) % n := Nat.mod_add_mod _ _ _
              have h3 : v.val + n - u.val = v.val + (n - u.val) := by omega
              have h4 : u.val + (s.val % (n - 1) + 1) + n - u.val =
                  u.val + (s.val % (n - 1) + 1) + (n - u.val) := by omega
              rw [h3, h4, ← h2, h1]
            have hsimp : (u.val + (s.val % (n - 1) + 1) + n - u.val) % n =
                s.val % (n - 1) + 1 := by
              rw [show u.val + (s.val % (n - 1) + 1) + n - u.val =
                (s.val % (n - 1) + 1) + n by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hlt_s]
            rw [← hsimp, hmod]
          omega
        · intro hmod
          have hsh_eq : s.val % (n - 1) + 1 = sh := by omega
          apply Fin.ext
          dsimp [cyclicPerm]
          rw [hsh_eq]
          dsimp only [sh]
          rw [Nat.add_mod_mod]
          have hsum : u.val + (v.val + n - u.val) = v.val + n := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hv']
      have hcard :
          (Finset.univ.filter fun s : Fin (roundRobinMakespan n B) ↦
            cyclicPerm n (s.val % (n - 1) + 1) u = v).card = m := by
        let e : Fin m ↪ Fin (roundRobinMakespan n B) :=
          { toFun := fun r ↦ ⟨r.val * (n - 1) + (sh - 1), by
              dsimp only [roundRobinMakespan]
              have hr := r.isLt
              have h1 : r.val + 1 ≤ m := hr
              have h2 : (r.val + 1) * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right _ h1
              have h3 : r.val * (n - 1) + (n - 1) = (r.val + 1) * (n - 1) := by ring
              have h4 : m * (n - 1) = Nat.ceil (B / (n : ℝ)) * (n - 1) := rfl
              omega⟩
            inj' := fun r₁ r₂ heq ↦ by
              have hv' : r₁.val * (n - 1) + (sh - 1) = r₂.val * (n - 1) + (sh - 1) :=
                congrArg Fin.val heq
              have hmul : r₁.val * (n - 1) = r₂.val * (n - 1) := by omega
              exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hmul) }
        have hset : (Finset.univ.filter fun s : Fin (roundRobinMakespan n B) ↦
            cyclicPerm n (s.val % (n - 1) + 1) u = v) = Finset.univ.map e := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcond_iff, Finset.mem_map]
          constructor
          · intro hmod
            have hdiv_lt : s.val / (n - 1) < m := by
              have hs := s.isLt
              dsimp only [roundRobinMakespan] at hs
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
            refine ⟨⟨s.val / (n - 1), hdiv_lt⟩, ?_⟩
            apply Fin.ext
            change (s.val / (n - 1)) * (n - 1) + (sh - 1) = s.val
            rw [← hmod, Nat.mul_comm, Nat.div_add_mod]
          · rintro ⟨r, rfl⟩
            change (r.val * (n - 1) + (sh - 1)) % (n - 1) = sh - 1
            rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hset, Finset.card_map, Finset.card_fin]
      rw [hcard]
      exact mul_div_cancel₀ _ (ne_of_gt hm_real_pos)
  have hfeas : IsFeasibleRouting (uniformDemand n B) f :=
    ⟨hnonneg,
     outPhysFlow_le_one_of_usesSchedule hnonneg huses hcap,
     inPhysFlow_le_one_of_usesSchedule hnonneg huses hcap,
     fun u v ↦ by simpa only [uniformDemand_apply] using le_of_eq (hpair u v).symm⟩
  have hT_le : (roundRobinMakespan n B : ℝ) ≤ 2 * B := by
    dsimp only [roundRobinMakespan]
    have hm_lt : (m : ℝ) < B / (n : ℝ) + 1 := Nat.ceil_lt_add_one (le_of_lt (div_pos hB hn_real))
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    have hmul : (m : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn1_le (Nat.cast_nonneg m)
    have hBn_mul : (m : ℝ) * (n : ℝ) < B + (n : ℝ) := by
      have h1 : (m : ℝ) * (n : ℝ) < (B / (n : ℝ) + 1) * (n : ℝ) :=
        mul_lt_mul_of_pos_right hm_lt hn_real
      have h2 : (B / (n : ℝ) + 1) * (n : ℝ) = B + (n : ℝ) := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hn_real), one_mul]
      linarith
    push_cast
    linarith
  have havg : avgCompletionTime (uniformDemand n B) f ≤ 2 * B := by
    have hDpos : 0 < totalDemand (uniformDemand n B) := by
      rw [totalDemand_uniformDemand hn_pos B]; exact mul_pos hn_real hB
    have hexact : ∀ u v, pairFlow f u v = uniformDemand n B u v := fun u v ↦ by
      rw [uniformDemand_apply]; exact hpair u v
    exact le_trans (avgCompletionTime_le_makespan_of_exact hnonneg hexact hDpos) hT_le
  exact ⟨hfeas, huses, isIntegral_of_usesSchedule hnonneg huses, hdir, hpair, hT_le, havg⟩

end Papers.arxiv_2511_12854
