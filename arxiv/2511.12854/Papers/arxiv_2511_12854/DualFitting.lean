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

public import Papers.arxiv_2511_12854.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indirect Coflow Scheduling: Dual Fitting Framework (Section 3)

Formalization of the linear programs `(PS)`, `(PR)`, `(DS)`, `(DR)`, weak duality,
Equation (1) (`eq:optrs`), Lemma `lem:dual-feasible`, and Lemma `lemma:dual-obj` from
Section 3 of Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, and Tegan Wilson,
*Indirect Coflow Scheduling* (`arXiv:2511.12854`, `main.tex` lines 758–945).

## Main definitions

- `IsSenderPrimalFeasible`, `IsReceiverPrimalFeasible`, `primalObj`: primal LPs `(PS)`, `(PR)`.
- `IsSenderDualFeasible`, `IsReceiverDualFeasible`, `senderDualObj`, `receiverDualObj`:
  dual LPs `(DS)`, `(DR)`.
- `IsDirectMatchingSchedule`, `IsMaximalDirectSchedule`, `resDemand`, `resSender`, `resReceiver`,
  `dualAlphaS`, `dualBetaS`, `dualAlphaR`, `dualBetaR`: direct fractional matching schedules
  and dual fitting assignments.

## Main results

- `weak_duality_sender`, `weak_duality_receiver`: weak LP duality for `(PS)/(DS)` and `(PR)/(DR)`.
- `sender_bound_le_four_mul_opt`, `receiver_bound_le_four_mul_opt`: Equation (1) (`eq:optrs`,
  `main.tex` lines 779–788).
- `dual_feasible_sender`, `dual_feasible_receiver`: Lemma `lem:dual-feasible`
  (`main.tex` lines 933–937).
- `dual_obj_sum_ge_half_shifted`, `dual_obj_sum_ge_half_of_int`: Lemma `lemma:dual-obj`
  (`main.tex` lines 887–889).
-/

public section

namespace Papers.arxiv_2511_12854

/-! ### Primal and Dual Linear Programs `(PS)`, `(PR)`, `(DS)`, `(DR)` -/

/-- Objective value of primal LP `(PS)` or `(PR)` on 1-indexed time slots `t.val + 1`. -/
@[expose] def primalObj {n T : ℕ} (x : Fin n → Fin n → Fin T → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, ((t.val + 1 : ℕ) : ℝ) * x i j t

/-- Feasibility for the Sender Bound primal LP `(PS)` (`main.tex` lines 805–810). -/
structure IsSenderPrimalFeasible {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Fin n → Fin T → ℝ) : Prop where
  /-- Variables are nonnegative. -/
  nonneg : ∀ i j t, 0 ≤ x i j t
  /-- Every demand entry is covered. -/
  demand_sat : ∀ i j, D i j ≤ ∑ t : Fin T, x i j t
  /-- Outgoing rate per sender per time step is at most `1 / 4`. -/
  sender_cap : ∀ i t, ∑ j : Fin n, x i j t ≤ 1 / 4

/-- Feasibility for the Receiver Bound primal LP `(PR)` (`main.tex` lines 821–826). -/
structure IsReceiverPrimalFeasible {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → Fin n → Fin T → ℝ) : Prop where
  /-- Variables are nonnegative. -/
  nonneg : ∀ i j t, 0 ≤ x i j t
  /-- Every demand entry is covered. -/
  demand_sat : ∀ i j, D i j ≤ ∑ t : Fin T, x i j t
  /-- Incoming rate per receiver per time step is at most `1 / 4`. -/
  receiver_cap : ∀ j t, ∑ i : Fin n, x i j t ≤ 1 / 4

/-- Objective value of dual LP `(DS)` (`main.tex` line 841). -/
@[expose] def senderDualObj {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → Fin n → ℝ) (β : Fin n → Fin T → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, D i j * α i j) - ∑ i : Fin n, ∑ t : Fin T, β i t

/-- Objective value of dual LP `(DR)` (`main.tex` line 854). -/
@[expose] def receiverDualObj {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (α : Fin n → Fin n → ℝ) (β : Fin n → Fin T → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, D i j * α i j) - ∑ j : Fin n, ∑ t : Fin T, β j t

/-- Feasibility for the Sender Bound dual LP `(DS)` (`main.tex` lines 841–844). -/
structure IsSenderDualFeasible {n T : ℕ} (α : Fin n → Fin n → ℝ) (β : Fin n → Fin T → ℝ) : Prop
    where
  /-- `α` variables are nonnegative. -/
  alpha_nonneg : ∀ i j, 0 ≤ α i j
  /-- `β` variables are nonnegative. -/
  beta_nonneg : ∀ i t, 0 ≤ β i t
  /-- Dual constraint `α_{ij} - (t + 1) ≤ 4 β_{it}`. -/
  dual_ineq : ∀ i j (t : Fin T), α i j - ((t.val + 1 : ℕ) : ℝ) ≤ 4 * β i t

/-- Feasibility for the Receiver Bound dual LP `(DR)` (`main.tex` lines 854–857). -/
structure IsReceiverDualFeasible {n T : ℕ} (α : Fin n → Fin n → ℝ) (β : Fin n → Fin T → ℝ) : Prop
    where
  /-- `α` variables are nonnegative. -/
  alpha_nonneg : ∀ i j, 0 ≤ α i j
  /-- `β` variables are nonnegative. -/
  beta_nonneg : ∀ j t, 0 ≤ β j t
  /-- Dual constraint `α_{ij} - (t + 1) ≤ 4 β_{jt}`. -/
  dual_ineq : ∀ i j (t : Fin T), α i j - ((t.val + 1 : ℕ) : ℝ) ≤ 4 * β j t

/-- Weak duality between `(PS)` and `(DS)`. -/
theorem weak_duality_sender {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → Fin n → Fin T → ℝ} {α : Fin n → Fin n → ℝ} {β : Fin n → Fin T → ℝ}
    (hx : IsSenderPrimalFeasible D x) (hd : IsSenderDualFeasible α β) :
    senderDualObj D α β ≤ primalObj x := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, D i j * α i j ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, x i j t * α i j := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hx.demand_sat i j) (hd.alpha_nonneg i j)
  have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T,
      (α i j - ((t.val + 1 : ℕ) : ℝ)) * x i j t ≤
      ∑ i : Fin n, ∑ t : Fin T, β i t := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (α i j - ((t.val + 1 : ℕ) : ℝ)) * x i j t
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (4 * β i t) * x i j t := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_right (hd.dual_ineq i j t) (hx.nonneg i j t)
      _ = ∑ i : Fin n, ∑ t : Fin T, (4 * β i t) * ∑ j : Fin n, x i j t := by
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, ∑ t : Fin T, (4 * β i t) * (1 / 4) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_left (hx.sender_cap i t) (by linarith [hd.beta_nonneg i t])
      _ = ∑ i : Fin n, ∑ t : Fin T, β i t := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro t _
          ring
  have hdiff :
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (α i j - ((t.val + 1 : ℕ) : ℝ)) * x i j t =
      (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, x i j t * α i j) - primalObj x := by
    rw [primalObj]
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro t _
    ring
  rw [senderDualObj]
  linarith

/-- Weak duality between `(PR)` and `(DR)`. -/
theorem weak_duality_receiver {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → Fin n → Fin T → ℝ} {α : Fin n → Fin n → ℝ} {β : Fin n → Fin T → ℝ}
    (hx : IsReceiverPrimalFeasible D x) (hd : IsReceiverDualFeasible α β) :
    receiverDualObj D α β ≤ primalObj x := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, D i j * α i j ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, x i j t * α i j := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hx.demand_sat i j) (hd.alpha_nonneg i j)
  have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T,
      (α i j - ((t.val + 1 : ℕ) : ℝ)) * x i j t ≤
      ∑ j : Fin n, ∑ t : Fin T, β j t := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (α i j - ((t.val + 1 : ℕ) : ℝ)) * x i j t
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (4 * β j t) * x i j t := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_right (hd.dual_ineq i j t) (hx.nonneg i j t)
      _ = ∑ j : Fin n, ∑ t : Fin T, (4 * β j t) * ∑ i : Fin n, x i j t := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro t _
          rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin n, ∑ t : Fin T, (4 * β j t) * (1 / 4) := by
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_left (hx.receiver_cap j t) (by linarith [hd.beta_nonneg j t])
      _ = ∑ j : Fin n, ∑ t : Fin T, β j t := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro t _
          ring
  have hdiff :
      ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, (α i j - ((t.val + 1 : ℕ) : ℝ)) * x i j t =
      (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T, x i j t * α i j) - primalObj x := by
    rw [primalObj]
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro t _
    ring
  rw [receiverDualObj]
  linarith

/-! ### Equation (1): Relating Indirect Fractional Routings to `(PS)` and `(PR)` -/

/-- Embedding of `Fin T × Fin 4` into `Fin T'` via `(s, k) ↦ 4 * s + k`. -/
private def repFourEmb {T T' : ℕ} (hT' : 4 * T ≤ T') : Fin T × Fin 4 ↪ Fin T' where
  toFun p := ⟨4 * p.1.val + p.2.val, by omega⟩
  inj' p q h := by
    have hv : 4 * p.1.val + p.2.val = 4 * q.1.val + q.2.val := congrArg Fin.val h
    have hp2 := p.2.isLt
    have hq2 := q.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- General weighted sum identity for 4-fold slot replication. -/
private theorem sum_replicate_four_general {T T' : ℕ} (hT' : 4 * T ≤ T')
    (w : Fin T' → ℝ) (g : Fin T → ℝ) :
    ∑ r : Fin T', w r *
      (if hr : r.val / 4 < T then (1 / 4 : ℝ) * g ⟨r.val / 4, hr⟩ else 0) =
    ∑ s : Fin T, (∑ k : Fin 4, w (repFourEmb hT' (s, k))) * ((1 / 4 : ℝ) * g s) := by
  have hsub :
      ∑ r : Fin T', w r *
        (if hr : r.val / 4 < T then (1 / 4 : ℝ) * g ⟨r.val / 4, hr⟩ else 0) =
      ∑ r ∈ Finset.univ.map (repFourEmb hT'), w r *
        (if hr : r.val / 4 < T then (1 / 4 : ℝ) * g ⟨r.val / 4, hr⟩ else 0) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hrnot
    have hnot : ¬ r.val / 4 < T := by
      intro hlt
      apply hrnot
      rw [Finset.mem_map]
      refine ⟨(⟨r.val / 4, hlt⟩, ⟨r.val % 4, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, ?_⟩
      apply Fin.ext
      change 4 * (r.val / 4) + r.val % 4 = r.val
      omega
    rw [dite_eq_right hnot, mul_zero]
  rw [hsub, Finset.sum_map, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro s _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  have hval : (repFourEmb hT' (s, k)).val = 4 * s.val + k.val := rfl
  have hdiv : (repFourEmb hT' (s, k)).val / 4 = s.val := by
    rw [hval]; have := k.isLt; omega
  have hlt : (repFourEmb hT' (s, k)).val / 4 < T := by rw [hdiv]; exact s.isLt
  rw [dite_eq_left hlt]
  have hfin : (⟨(repFourEmb hT' (s, k)).val / 4, hlt⟩ : Fin T) = s := Fin.ext hdiv
  rw [hfin]

private theorem sum_replicate_four {T T' : ℕ} (hT' : 4 * T ≤ T') (g : Fin T → ℝ) :
    ∑ r : Fin T', (if hr : r.val / 4 < T then (1 / 4 : ℝ) * g ⟨r.val / 4, hr⟩ else 0) =
      ∑ s : Fin T, g s := by
  have h := sum_replicate_four_general hT' (fun _ ↦ (1 : ℝ)) g
  simp only [one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h
  rw [h]
  apply Finset.sum_congr rfl; intro s _; ring

private theorem sum_weighted_replicate_four {T T' : ℕ} (hT' : 4 * T ≤ T') (g : Fin T → ℝ) :
    ∑ r : Fin T', ((r.val + 1 : ℕ) : ℝ) *
      (if hr : r.val / 4 < T then (1 / 4 : ℝ) * g ⟨r.val / 4, hr⟩ else 0) =
      ∑ s : Fin T, (4 * ((s.val + 1 : ℕ) : ℝ) - 3 / 2) * g s := by
  rw [sum_replicate_four_general hT' (fun r ↦ ((r.val + 1 : ℕ) : ℝ)) g]
  apply Finset.sum_congr rfl; intro s _
  have hsum4 : ∑ k : Fin 4, (((repFourEmb hT' (s, k)).val + 1 : ℕ) : ℝ) =
      16 * (s.val : ℝ) + 10 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    change (((4 * s.val + 0 + 1 : ℕ) : ℝ) +
      (((4 * s.val + 1 + 1 : ℕ) : ℝ) +
      (((4 * s.val + 2 + 1 : ℕ) : ℝ) + ((4 * s.val + 3 + 1 : ℕ) : ℝ)))) = _
    push_cast
    ring
  rw [hsum4]
  push_cast
  ring

/-- Shared replication helper: given any choice of step `stepFn P : Fin T` for each path
`P` with `P.src ≠ P.dst` satisfying `(stepFn P).val < P.completionTime`, replicating the
induced per-step flows 4-fold satisfies nonnegativity, demand coverage for `offDiagDemand D`,
and the `4 * opt - (3/2) * ∑ D_off` objective bound. -/
private theorem replicated_primal_of_stepFn {n T T' : ℕ} (hT' : 4 * T ≤ T')
    {D : Matrix (Fin n) (Fin n) ℝ} {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f)
    (stepFn : TimePath n T → Fin T)
    (hstep_lt : ∀ P : TimePath n T, P.src ≠ P.dst → (stepFn P).val < P.completionTime) :
    let g : Fin n → Fin n → Fin T → ℝ := fun i j s ↦
      ∑ P : TimePath n T with P.src = i ∧ P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s, f P
    let x : Fin n → Fin n → Fin T' → ℝ := fun i j r ↦
      if hr : r.val / 4 < T then (1 / 4 : ℝ) * g i j ⟨r.val / 4, hr⟩ else 0
    (∀ i j r, 0 ≤ x i j r) ∧
    (∀ i j, offDiagDemand D i j ≤ ∑ r : Fin T', x i j r) ∧
    primalObj x ≤
      4 * (∑ P : TimePath n T with P.src ≠ P.dst, (P.completionTime : ℝ) * f P) -
        (3 / 2) * totalDemand (offDiagDemand D) := by
  classical
  intro g x
  have hg_nonneg : ∀ i j s, 0 ≤ g i j s := fun i j s ↦
    Finset.sum_nonneg fun P _ ↦ hf.nonneg P
  have hg_diag : ∀ i s, g i i s = 0 := by
    intro i s
    apply Finset.sum_eq_zero; intro P hP
    rw [Finset.mem_filter] at hP
    exact False.elim (hP.2.2.2.1 (hP.2.1.trans hP.2.2.1.symm))
  have hg_sum : ∀ i j, i ≠ j → ∑ s : Fin T, g i j s = pairFlow f i j := by
    intro i j hij
    simp only [g, pairFlow_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun P : TimePath n T ↦ P.src = i ∧ P.dst = j)
      (t := (Finset.univ : Finset (Fin T)))
      (g := stepFn) (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hj, _, hs⟩; exact ⟨⟨hi, hj⟩, hs⟩
    · rintro ⟨⟨hi, hj⟩, hs⟩; exact ⟨hi, hj, hi.symm ▸ hj.symm ▸ hij, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j r
    dsimp only [x]
    split_ifs
    · exact mul_nonneg (by norm_num) (hg_nonneg i j _)
    · exact le_rfl
  · intro i j
    rw [sum_replicate_four hT' (g i j), offDiagDemand_apply]
    by_cases hij : i = j
    · subst hij
      simp [hg_diag]
    · simp only [hij, ↓reduceIte]
      rw [hg_sum i j hij]
      exact hf.demand_sat i j
  · have hobj : primalObj x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, (4 * ((s.val + 1 : ℕ) : ℝ) - 3 / 2) * g i j s := by
      rw [primalObj]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      exact sum_weighted_replicate_four hT' (g i j)
    rw [hobj]
    have hstep1 :
        ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * g i j s ≤
        ∑ P : TimePath n T with P.src ≠ P.dst, (P.completionTime : ℝ) * f P := by
      have hcollapse :
          ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * g i j s =
          ∑ P : TimePath n T with P.src ≠ P.dst, (((stepFn P).val + 1 : ℕ) : ℝ) * f P := by
        simp only [g, Finset.mul_sum]
        have hcomm :
            ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T,
              ∑ P : TimePath n T with P.src = i ∧ P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s,
                ((s.val + 1 : ℕ) : ℝ) * f P =
            ∑ s : Fin T, ∑ i : Fin n, ∑ j : Fin n,
              ∑ P : TimePath n T with P.src = i ∧ P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s,
                ((s.val + 1 : ℕ) : ℝ) * f P := by
          calc
            _ = ∑ i : Fin n, ∑ s : Fin T, ∑ j : Fin n,
                  ∑ P : TimePath n T with P.src = i ∧ P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s,
                    ((s.val + 1 : ℕ) : ℝ) * f P :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
        rw [hcomm]
        trans ∑ s : Fin T, ∑ P : TimePath n T with P.src ≠ P.dst ∧ stepFn P = s,
            ((s.val + 1 : ℕ) : ℝ) * f P
        · apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_product']
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun P : TimePath n T ↦ P.src ≠ P.dst ∧ stepFn P = s)
            (t := (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)))
            (g := fun P ↦ (P.src, P.dst))
            (fun _ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)]
          apply Finset.sum_congr rfl; intro p _
          apply Finset.sum_congr _ fun _ _ ↦ rfl
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
          tauto
        · rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun P : TimePath n T ↦ P.src ≠ P.dst)
            (t := (Finset.univ : Finset (Fin T)))
            (g := stepFn) (fun _ _ ↦ Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr
          · ext P
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          · intro P hP
            rw [Finset.mem_filter] at hP
            rw [hP.2]
      rw [hcollapse]
      apply Finset.sum_le_sum; intro P hP
      rw [Finset.mem_filter] at hP
      have hle : (((stepFn P).val + 1 : ℕ) : ℝ) ≤ (P.completionTime : ℝ) := by
        exact_mod_cast hstep_lt P hP.2
      exact mul_le_mul_of_nonneg_right hle (hf.nonneg P)
    have hstep2 :
        totalDemand (offDiagDemand D) ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, g i j s := by
      rw [totalDemand_eq_sum]
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      rw [offDiagDemand_apply]
      by_cases hij : i = j
      · subst hij; simp [hg_diag]
      · simp only [hij, ↓reduceIte]
        rw [hg_sum i j hij]
        exact hf.demand_sat i j
    have hrewrite :
        ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, (4 * ((s.val + 1 : ℕ) : ℝ) - 3 / 2) * g i j s =
        4 * (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * g i j s) -
        (3 / 2) * (∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, g i j s) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hrewrite]
    linarith

/-- Equation (1) (`eq:optrs`, `main.tex` lines 779–788), Sender Bound direction:
any feasible indirect fractional routing `f` of makespan `T` induces a feasible solution to
`(PS)` on any horizon `T' ≥ 4 * T` for `offDiagDemand D` with objective at most
`4 * (off-diagonal completion time of f) - (3 / 2) * totalDemand (offDiagDemand D)`. -/
theorem sender_bound_le_four_mul_opt {n T T' : ℕ} (hT' : 4 * T ≤ T')
    {D : Matrix (Fin n) (Fin n) ℝ} {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f) :
    ∃ x : Fin n → Fin n → Fin T' → ℝ,
      IsSenderPrimalFeasible (offDiagDemand D) x ∧
      primalObj x ≤
        4 * (∑ P : TimePath n T with P.src ≠ P.dst, (P.completionTime : ℝ) * f P) -
          (3 / 2) * totalDemand (offDiagDemand D) := by
  classical
  let stepFn : TimePath n T → Fin T := fun P ↦
    if h : P.src ≠ P.dst then Classical.choose (timePath_exists_first_physEdge P h) else P.arrival
  have hstep_lt : ∀ P : TimePath n T, P.src ≠ P.dst → (stepFn P).val < P.completionTime := by
    intro P hne
    dsimp only [stepFn]
    rw [dite_eq_left hne]
    exact (Classical.choose_spec (timePath_exists_first_physEdge P hne)).1
  have hcore := replicated_primal_of_stepFn hT' hf stepFn hstep_lt
  set g : Fin n → Fin n → Fin T → ℝ := fun i j s ↦
    ∑ P : TimePath n T with P.src = i ∧ P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s, f P
  set x : Fin n → Fin n → Fin T' → ℝ := fun i j r ↦
    if hr : r.val / 4 < T then (1 / 4 : ℝ) * g i j ⟨r.val / 4, hr⟩ else 0
  have hg_cap : ∀ i s, ∑ j : Fin n, g i j s ≤ 1 := by
    intro i s
    have hle : ∑ j : Fin n, g i j s ≤ outPhysFlow f s i := by
      have hlhs :
          ∑ j : Fin n, g i j s =
          ∑ P : TimePath n T with P.src = i ∧ P.src ≠ P.dst ∧ stepFn P = s, f P := by
        simp only [g]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun P : TimePath n T ↦
            P.src = i ∧ P.src ≠ P.dst ∧ stepFn P = s)
          (t := (Finset.univ : Finset (Fin n)))
          (g := TimePath.dst) (fun _ _ ↦ Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr _ fun _ _ ↦ rfl
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hrhs : outPhysFlow f s i =
          ∑ P : TimePath n T with ∃ b : Fin n, P.usesPhysEdge s i b, f P := by
        simp only [outPhysFlow_eq_sum, physEdgeFlow_eq_sum]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun P : TimePath n T ↦ ∃ b : Fin n, P.usesPhysEdge s i b)
          (t := (Finset.univ : Finset (Fin n)))
          (g := fun P ↦ if h : ∃ b : Fin n, P.usesPhysEdge s i b then Classical.choose h else i)
          (fun _ _ ↦ Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr _ fun _ _ ↦ rfl
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hP
          have hex : ∃ b' : Fin n, P.usesPhysEdge s i b' := ⟨b, hP⟩
          refine ⟨hex, ?_⟩
          rw [dite_eq_left hex]
          exact (TimePath.usesPhysEdge_unique (Classical.choose_spec hex) hP).2
        · rintro ⟨hex, heq⟩
          rw [dite_eq_left hex] at heq
          exact heq ▸ Classical.choose_spec hex
      rw [hlhs, hrhs]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro P hP
        rw [Finset.mem_filter] at hP ⊢
        rcases hP.2 with ⟨hi, hne, hst⟩
        have hs_eq : Classical.choose (timePath_exists_first_physEdge P hne) = s := by
          dsimp only [stepFn] at hst
          rw [dite_eq_left hne] at hst
          exact hst
        rcases (Classical.choose_spec (timePath_exists_first_physEdge P hne)).2 with ⟨b, hb⟩
        exact ⟨Finset.mem_univ _, b, hs_eq ▸ hi ▸ hb⟩
      · intro P _ _; exact hf.nonneg P
    exact le_trans hle (hf.out_cap s i)
  refine ⟨x, ⟨hcore.1, hcore.2.1, ?_⟩, hcore.2.2⟩
  intro i r
  dsimp only [x]
  split_ifs with hr
  · rw [← Finset.mul_sum]
    have := hg_cap i ⟨r.val / 4, hr⟩
    linarith
  · simp

/-- Equation (1) (`eq:optrs`, `main.tex` lines 779–788), Receiver Bound direction:
any feasible indirect fractional routing `f` of makespan `T` induces a feasible solution to
`(PR)` on any horizon `T' ≥ 4 * T` for `offDiagDemand D` with objective at most
`4 * (off-diagonal completion time of f) - (3 / 2) * totalDemand (offDiagDemand D)`. -/
theorem receiver_bound_le_four_mul_opt {n T T' : ℕ} (hT' : 4 * T ≤ T')
    {D : Matrix (Fin n) (Fin n) ℝ} {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f) :
    ∃ x : Fin n → Fin n → Fin T' → ℝ,
      IsReceiverPrimalFeasible (offDiagDemand D) x ∧
      primalObj x ≤
        4 * (∑ P : TimePath n T with P.src ≠ P.dst, (P.completionTime : ℝ) * f P) -
          (3 / 2) * totalDemand (offDiagDemand D) := by
  classical
  let stepFn : TimePath n T → Fin T := fun P ↦
    if h : P.src ≠ P.dst then Classical.choose (timePath_exists_last_physEdge P h) else P.arrival
  have hstep_lt : ∀ P : TimePath n T, P.src ≠ P.dst → (stepFn P).val < P.completionTime := by
    intro P hne
    dsimp only [stepFn]
    rw [dite_eq_left hne]
    exact (Classical.choose_spec (timePath_exists_last_physEdge P hne)).1
  have hcore := replicated_primal_of_stepFn hT' hf stepFn hstep_lt
  set g : Fin n → Fin n → Fin T → ℝ := fun i j s ↦
    ∑ P : TimePath n T with P.src = i ∧ P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s, f P
  set x : Fin n → Fin n → Fin T' → ℝ := fun i j r ↦
    if hr : r.val / 4 < T then (1 / 4 : ℝ) * g i j ⟨r.val / 4, hr⟩ else 0
  have hg_cap : ∀ j s, ∑ i : Fin n, g i j s ≤ 1 := by
    intro j s
    have hle : ∑ i : Fin n, g i j s ≤ inPhysFlow f s j := by
      have hlhs :
          ∑ i : Fin n, g i j s =
          ∑ P : TimePath n T with P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s, f P := by
        simp only [g]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun P : TimePath n T ↦
            P.dst = j ∧ P.src ≠ P.dst ∧ stepFn P = s)
          (t := (Finset.univ : Finset (Fin n)))
          (g := TimePath.src) (fun _ _ ↦ Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr _ fun _ _ ↦ rfl
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hrhs : inPhysFlow f s j =
          ∑ P : TimePath n T with ∃ a : Fin n, P.usesPhysEdge s a j, f P := by
        simp only [inPhysFlow_eq_sum, physEdgeFlow_eq_sum]
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter fun P : TimePath n T ↦ ∃ a : Fin n, P.usesPhysEdge s a j)
          (t := (Finset.univ : Finset (Fin n)))
          (g := fun P ↦ if h : ∃ a : Fin n, P.usesPhysEdge s a j then Classical.choose h else j)
          (fun _ _ ↦ Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr _ fun _ _ ↦ rfl
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hP
          have hex : ∃ a' : Fin n, P.usesPhysEdge s a' j := ⟨a, hP⟩
          refine ⟨hex, ?_⟩
          rw [dite_eq_left hex]
          exact (TimePath.usesPhysEdge_unique (Classical.choose_spec hex) hP).1
        · rintro ⟨hex, heq⟩
          rw [dite_eq_left hex] at heq
          exact heq ▸ Classical.choose_spec hex
      rw [hlhs, hrhs]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro P hP
        rw [Finset.mem_filter] at hP ⊢
        rcases hP.2 with ⟨hj, hne, hst⟩
        have hs_eq : Classical.choose (timePath_exists_last_physEdge P hne) = s := by
          dsimp only [stepFn] at hst
          rw [dite_eq_left hne] at hst
          exact hst
        rcases (Classical.choose_spec (timePath_exists_last_physEdge P hne)).2 with ⟨a, ha⟩
        exact ⟨Finset.mem_univ _, a, hs_eq ▸ hj ▸ ha⟩
      · intro P _ _; exact hf.nonneg P
    exact le_trans hle (hf.in_cap s j)
  refine ⟨x, ⟨hcore.1, hcore.2.1, ?_⟩, hcore.2.2⟩
  intro j r
  dsimp only [x]
  split_ifs with hr
  · rw [← Finset.mul_sum]
    have := hg_cap j ⟨r.val / 4, hr⟩
    linarith
  · simp

/-! ### Direct Fractional Matching Schedules and Dual Fitting
(`lem:dual-feasible`, `lemma:dual-obj`) -/

/-- A direct fractional matching schedule `M : Fin T → Matrix (Fin n) (Fin n) ℝ`
covering demand matrix `D`. -/
structure IsDirectMatchingSchedule {n T : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (M : Fin T → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Each transmitted amount is nonnegative. -/
  nonneg : ∀ s i j, 0 ≤ M s i j
  /-- Each sender transmits at most `1` unit per round. -/
  row_cap : ∀ s i, rowSum (M s) i ≤ 1
  /-- Each receiver accepts at most `1` unit per round. -/
  col_cap : ∀ s j, colSum (M s) j ≤ 1
  /-- Total transmitted data for each `(i, j)` equals `D i j`. -/
  covers : ∀ i j, ∑ s : Fin T, M s i j = D i j

/-- Residual demand `D_{ij}(t)` not yet transmitted before round `t`. -/
@[expose] def resDemand {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (i j : Fin n) : ℝ :=
  ∑ s : Fin T with t ≤ s.val, M s i j

/-- Expansion of `resDemand` as a filtered sum over rounds `s ≥ t`. -/
theorem resDemand_eq_sum {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (i j : Fin n) :
    resDemand M t i j = ∑ s : Fin T with t ≤ s.val, M s i j := rfl

/-- Residual outgoing demand `D^S_i(t)` of sender `i` before round `t`. -/
@[expose] def resSender {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, resDemand M t i j

/-- Residual incoming demand `D^R_j(t)` of receiver `j` before round `t`. -/
@[expose] def resReceiver {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ) (j : Fin n) : ℝ :=
  ∑ i : Fin n, resDemand M t i j

/-- A direct fractional matching schedule is maximal if whenever any demand `(i, j)` remains
strictly after round `s`, either sender `i` or receiver `j` is saturated at round `s`. -/
@[expose] def IsMaximalDirectSchedule {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (s : Fin T) (i j : Fin n),
    0 < resDemand M (s.val + 1) i j → rowSum (M s) i = 1 ∨ colSum (M s) j = 1

/-- 1-indexed total completion time of a direct matching schedule `M`. -/
@[expose] def directScheduleCost {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * M s i j

/-- Expansion of `directScheduleCost` as a triple sum over `(i, j, s)`. -/
theorem directScheduleCost_eq_sum {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    directScheduleCost M =
      ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * M s i j := rfl

/-- 0-indexed shifted cost `∑ i, ∑ j, ∑ s, s * M s i j` of a direct matching schedule `M`. -/
@[expose] def directScheduleCostZero {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, (s.val : ℝ) * M s i j

/-- Relation `directScheduleCost M = directScheduleCostZero M + totalDemand D`. -/
theorem directScheduleCost_eq_zero_add_totalDemand {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ} (hM : IsDirectMatchingSchedule D M) :
    directScheduleCost M = directScheduleCostZero M + totalDemand D := by
  simp only [directScheduleCost, directScheduleCostZero, totalDemand_eq_sum, Nat.cast_add,
    Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  exact hM.covers i j

/-- Dual variable `α^S_{ij} = D^S_i(0)` (`main.tex` line 871). -/
@[expose] def dualAlphaS {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ) (i _ : Fin n) : ℝ :=
  resSender M 0 i

/-- Dual variable `β^S_{it} = (1 / 4) * D^S_i(t + 1)` for 1-indexed slot `t.val + 1`
(`main.tex` line 872). -/
@[expose] noncomputable def dualBetaS {n T T' : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (t : Fin T') : ℝ :=
  (1 / 4 : ℝ) * resSender M (t.val + 1) i

/-- Dual variable `α^R_{ij} = D^R_j(0)` (`main.tex` line 871). -/
@[expose] def dualAlphaR {n T : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ) (_ j : Fin n) : ℝ :=
  resReceiver M 0 j

/-- Dual variable `β^R_{jt} = (1 / 4) * D^R_j(t + 1)` for 1-indexed slot `t.val + 1`
(`main.tex` line 873). -/
@[expose] noncomputable def dualBetaR {n T T' : ℕ} (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (t : Fin T') : ℝ :=
  (1 / 4 : ℝ) * resReceiver M (t.val + 1) j

/-- Initial residual sender demand equals `rowSum D i`. -/
theorem resSender_zero {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ} (hM : IsDirectMatchingSchedule D M) (i : Fin n) :
    resSender M 0 i = rowSum D i := by
  simp only [resSender, resDemand, rowSum_eq_sum, Nat.zero_le, Finset.filter_true]
  exact Finset.sum_congr rfl fun j _ ↦ hM.covers i j

/-- Initial residual receiver demand equals `colSum D j`. -/
theorem resReceiver_zero {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ} (hM : IsDirectMatchingSchedule D M) (j : Fin n) :
    resReceiver M 0 j = colSum D j := by
  simp only [resReceiver, resDemand, colSum_eq_sum, Nat.zero_le, Finset.filter_true]
  exact Finset.sum_congr rfl fun i _ ↦ hM.covers i j

private theorem sum_filter_lt_le_card {T : ℕ} (k : ℕ) (g : Fin T → ℝ) (hg : ∀ s, g s ≤ 1) :
    ∑ s : Fin T with s.val < k, g s ≤ (k : ℝ) := by
  have hcard : (Finset.univ.filter fun s : Fin T ↦ s.val < k).card ≤ k := by
    have hsub : (Finset.univ.filter fun s : Fin T ↦ s.val < k).image Fin.val ⊆
        Finset.range k := by
      intro m hm
      rw [Finset.mem_image] at hm
      rcases hm with ⟨s, hs, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
    calc
      (Finset.univ.filter fun s : Fin T ↦ s.val < k).card
        = ((Finset.univ.filter fun s : Fin T ↦ s.val < k).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub
      _ = k := Finset.card_range k
  calc
    ∑ s : Fin T with s.val < k, g s
      ≤ ∑ _s : Fin T with _s.val < k, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hg s
    _ = ((Finset.univ.filter fun s : Fin T ↦ s.val < k).card : ℝ) := by simp
    _ ≤ (k : ℝ) := Nat.cast_le.mpr hcard

/-- Lemma `lem:dual-feasible` (`main.tex` lines 933–937), Sender Bound part:
`(dualAlphaS M, dualBetaS M)` is feasible for `(DS)` on any horizon `T'`. -/
theorem dual_feasible_sender {n T T' : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ} (hM : IsDirectMatchingSchedule D M) :
    IsSenderDualFeasible (dualAlphaS M) (dualBetaS (T' := T') M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    dsimp only [dualAlphaS, resSender, resDemand]
    exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ hM.nonneg s i j
  · intro i t
    dsimp only [dualBetaS, resSender, resDemand]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦ hM.nonneg s i j)
  · intro i _ t
    simp only [dualAlphaS, dualBetaS, resSender, resDemand]
    have hsplit :
        (∑ j : Fin n, ∑ s : Fin T with 0 ≤ s.val, M s i j) -
        (∑ j : Fin n, ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j) =
        ∑ s : Fin T with s.val < t.val + 1, rowSum (M s) i := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ j : Fin n, ∑ s : Fin T with s.val < t.val + 1, M s i j
      · apply Finset.sum_congr rfl; intro j _
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin T ↦ s.val < t.val + 1) (fun s ↦ M s i j)).symm
        have hge :
            (∑ s : Fin T with ¬ s.val < t.val + 1, M s i j) =
            ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j := by
          apply Finset.sum_congr _ fun _ _ ↦ rfl
          ext s; simp
        have h0 : (∑ s : Fin T with 0 ≤ s.val, M s i j) = ∑ s : Fin T, M s i j := by
          simp
        linarith
      · rw [Finset.sum_comm]
        rfl
    have hbound := sum_filter_lt_le_card (t.val + 1)
      (fun s ↦ rowSum (M s) i) (fun s ↦ hM.row_cap s i)
    linarith

/-- Lemma `lem:dual-feasible` (`main.tex` lines 933–937), Receiver Bound part:
`(dualAlphaR M, dualBetaR M)` is feasible for `(DR)` on any horizon `T'`. -/
theorem dual_feasible_receiver {n T T' : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ} (hM : IsDirectMatchingSchedule D M) :
    IsReceiverDualFeasible (dualAlphaR M) (dualBetaR (T' := T') M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ j
    dsimp only [dualAlphaR, resReceiver, resDemand]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ hM.nonneg s i j
  · intro j t
    dsimp only [dualBetaR, resReceiver, resDemand]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦ hM.nonneg s i j)
  · intro _ j t
    simp only [dualAlphaR, dualBetaR, resReceiver, resDemand]
    have hsplit :
        (∑ i : Fin n, ∑ s : Fin T with 0 ≤ s.val, M s i j) -
        (∑ i : Fin n, ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j) =
        ∑ s : Fin T with s.val < t.val + 1, colSum (M s) j := by
      rw [← Finset.sum_sub_distrib]
      trans ∑ i : Fin n, ∑ s : Fin T with s.val < t.val + 1, M s i j
      · apply Finset.sum_congr rfl; intro i _
        have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun s : Fin T ↦ s.val < t.val + 1) (fun s ↦ M s i j)).symm
        have hge :
            (∑ s : Fin T with ¬ s.val < t.val + 1, M s i j) =
            ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j := by
          apply Finset.sum_congr _ fun _ _ ↦ rfl
          ext s; simp
        have h0 : (∑ s : Fin T with 0 ≤ s.val, M s i j) = ∑ s : Fin T, M s i j := by
          simp
        linarith
      · rw [Finset.sum_comm]
        rfl
    have hbound := sum_filter_lt_le_card (t.val + 1)
      (fun s ↦ colSum (M s) j) (fun s ↦ hM.col_cap s j)
    linarith

/-- Key round bound for maximal schedules: if `0 < M s i j`, then
`s.val < rowSum D i + colSum D j - D i j`. -/
theorem step_lt_rowSum_add_colSum_sub {n T : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin T → Matrix (Fin n) (Fin n) ℝ} (hM : IsDirectMatchingSchedule D M)
    (hmax : IsMaximalDirectSchedule M) {s : Fin T} {i j : Fin n} (hpos : 0 < M s i j) :
    (s.val : ℝ) < rowSum D i + colSum D j - D i j := by
  let w : Fin T → ℝ := fun r ↦ rowSum (M r) i + colSum (M r) j - M r i j
  have hprior : ∀ r : Fin T, r.val < s.val → 1 ≤ w r := by
    intro r hrs
    have hrem : 0 < resDemand M (r.val + 1) i j := by
      calc
        0 < M s i j := hpos
        _ ≤ ∑ q : Fin T with r.val + 1 ≤ q.val, M q i j :=
          Finset.single_le_sum (fun q _ ↦ hM.nonneg q i j)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hrs⟩)
    have hle_row : M r i j ≤ rowSum (M r) i :=
      Finset.single_le_sum (fun j' _ ↦ hM.nonneg r i j') (Finset.mem_univ j)
    have hle_col : M r i j ≤ colSum (M r) j :=
      Finset.single_le_sum (fun i' _ ↦ hM.nonneg r i' j) (Finset.mem_univ i)
    dsimp only [w]
    rcases hmax r i j hrem with hsat | hsat <;> linarith
  have hnonneg_term : ∀ r : Fin T, 0 ≤ w r := by
    intro r
    have hle_row : M r i j ≤ rowSum (M r) i :=
      Finset.single_le_sum (fun j' _ ↦ hM.nonneg r i j') (Finset.mem_univ j)
    have hcol_nn : 0 ≤ colSum (M r) j := Finset.sum_nonneg fun i' _ ↦ hM.nonneg r i' j
    dsimp only [w]
    linarith
  have hpos_s : 0 < w s := by
    have hle_row : M s i j ≤ rowSum (M s) i :=
      Finset.single_le_sum (fun j' _ ↦ hM.nonneg s i j') (Finset.mem_univ j)
    have hle_col : M s i j ≤ colSum (M s) j :=
      Finset.single_le_sum (fun i' _ ↦ hM.nonneg s i' j) (Finset.mem_univ i)
    dsimp only [w]
    linarith
  have hcard : (Finset.univ.filter fun r : Fin T ↦ r.val < s.val).card = s.val := by
    have himg : (Finset.univ.filter fun r : Fin T ↦ r.val < s.val).image Fin.val =
        Finset.range s.val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩; exact hr
      · intro hk; exact ⟨⟨k, lt_trans hk s.isLt⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hsum_all : ∑ r : Fin T, w r = rowSum D i + colSum D j - D i j := by
    simp only [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, rowSum_eq_sum, colSum_eq_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun r i' ↦ M r i' j)]
    simp only [hM.covers]
  have hsplit : (∑ r : Fin T with r.val < s.val, w r) + w s ≤ ∑ r : Fin T, w r := by
    have hnotmem : s ∉ Finset.univ.filter fun r : Fin T ↦ r.val < s.val := by simp
    rw [add_comm, ← Finset.sum_insert hnotmem]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦ hnonneg_term r
  have hlt_sum : (s.val : ℝ) ≤ ∑ r : Fin T with r.val < s.val, w r := by
    calc
      (s.val : ℝ) = ((Finset.univ.filter fun r : Fin T ↦ r.val < s.val).card : ℝ) := by
        exact_mod_cast hcard.symm
      _ = ∑ _r : Fin T with _r.val < s.val, (1 : ℝ) := by simp
      _ ≤ ∑ r : Fin T with r.val < s.val, w r :=
        Finset.sum_le_sum fun r hr ↦ hprior r (Finset.mem_filter.mp hr).2
  linarith

/-- Sum of `dualBetaS` and `dualBetaR` over horizon `T' ≥ T` equals
`(1 / 2) * directScheduleCostZero M`. -/
private theorem sum_dualBeta_eq_half_costZero {n T T' : ℕ} (hT' : T ≤ T')
    (M : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ t : Fin T', dualBetaS M i t) +
      (∑ j : Fin n, ∑ t : Fin T', dualBetaR M j t) =
      (1 / 2 : ℝ) * directScheduleCostZero M := by
  have hcount : ∀ s : Fin T,
      (Finset.univ.filter fun t : Fin T' ↦ t.val + 1 ≤ s.val).card = s.val := by
    intro s
    have himg : (Finset.univ.filter fun t : Fin T' ↦ t.val + 1 ≤ s.val).image Fin.val =
        Finset.range s.val := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩; omega
      · intro hk
        exact ⟨⟨k, lt_of_lt_of_le (lt_trans hk s.isLt) hT'⟩,
          Nat.succ_le_of_lt hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  have hsum_res :
      ∑ t : Fin T', ∑ i : Fin n, ∑ j : Fin n, resDemand M (t.val + 1) i j =
        directScheduleCostZero M := by
    simp only [resDemand, directScheduleCostZero]
    calc
      ∑ t : Fin T', ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j
        = ∑ i : Fin n, ∑ t : Fin T', ∑ j : Fin n, ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin T', ∑ s : Fin T with t.val + 1 ≤ s.val, M s i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin T, (s.val : ℝ) * M s i j := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          rw [← Finset.sum_filter, Finset.sum_const, hcount s, nsmul_eq_mul]
  have hS : ∑ i : Fin n, ∑ t : Fin T', dualBetaS M i t =
      (1 / 4 : ℝ) * directScheduleCostZero M := by
    simp only [dualBetaS, resSender, ← Finset.mul_sum]
    rw [Finset.sum_comm, hsum_res]
  have hR : ∑ j : Fin n, ∑ t : Fin T', dualBetaR M j t =
      (1 / 4 : ℝ) * directScheduleCostZero M := by
    simp only [dualBetaR, resReceiver, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (1 / 4 : ℝ) * ∑ t : Fin T', ∑ i : Fin n, ∑ j : Fin n, resDemand M (t.val + 1) i j
    · congr 1
      apply Finset.sum_congr rfl; intro t _
      exact Finset.sum_comm
    · rw [hsum_res]
  linarith

/-- Lemma `lemma:dual-obj` (`main.tex` lines 887–889), general nonnegative real version:
for any maximal direct fractional matching schedule `M` covering `D` on horizon `T' ≥ T`,
`DS(α^S, β^S) + DR(α^R, β^R) ≥ (1 / 2) * directScheduleCostZero M`. -/
theorem dual_obj_sum_ge_half_shifted {n T T' : ℕ} (hT' : T ≤ T')
    {D : Matrix (Fin n) (Fin n) ℝ} {M : Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDirectMatchingSchedule D M) (hmax : IsMaximalDirectSchedule M) :
    (1 / 2 : ℝ) * directScheduleCostZero M ≤
      senderDualObj D (dualAlphaS M) (dualBetaS (T' := T') M) +
        receiverDualObj D (dualAlphaR M) (dualBetaR (T' := T') M) := by
  have halpha : directScheduleCostZero M ≤
      (∑ i : Fin n, ∑ j : Fin n, D i j * dualAlphaS M i j) +
      (∑ i : Fin n, ∑ j : Fin n, D i j * dualAlphaR M i j) := by
    simp only [directScheduleCostZero, dualAlphaS, dualAlphaR,
      resSender_zero hM, resReceiver_zero hM]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    calc
      ∑ s : Fin T, (s.val : ℝ) * M s i j
        ≤ ∑ s : Fin T, (rowSum D i + colSum D j) * M s i j := by
          apply Finset.sum_le_sum; intro s _
          by_cases h0 : M s i j = 0
          · simp [h0]
          · have hpos : 0 < M s i j := lt_of_le_of_ne (hM.nonneg s i j) (Ne.symm h0)
            have hlt := step_lt_rowSum_add_colSum_sub hM hmax hpos
            have hDnn : 0 ≤ D i j := by
              rw [← hM.covers i j]
              exact Finset.sum_nonneg fun q _ ↦ hM.nonneg q i j
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpos)
      _ = (rowSum D i + colSum D j) * ∑ s : Fin T, M s i j := (Finset.mul_sum _ _ _).symm
      _ = D i j * rowSum D i + D i j * colSum D j := by rw [hM.covers i j]; ring
  have hbeta := sum_dualBeta_eq_half_costZero hT' M
  rw [senderDualObj, receiverDualObj]
  linarith

/-- Lemma `lemma:dual-obj` (`main.tex` lines 887–889), literal integer-demand version
(matching `main.tex` line 793 "every demand `D_{ij}` is an integer"):
`DS(α^S, β^S) + DR(α^R, β^R) ≥ (1 / 2) * directScheduleCost M`. -/
theorem dual_obj_sum_ge_half_of_int {n T T' : ℕ} (hT' : T ≤ T')
    {D : Matrix (Fin n) (Fin n) ℝ} {M : Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hM : IsDirectMatchingSchedule D M) (hmax : IsMaximalDirectSchedule M)
    (hInt : ∀ i j, ∃ k : ℕ, D i j = (k : ℝ)) :
    (1 / 2 : ℝ) * directScheduleCost M ≤
      senderDualObj D (dualAlphaS M) (dualBetaS (T' := T') M) +
        receiverDualObj D (dualAlphaR M) (dualBetaR (T' := T') M) := by
  have halpha : directScheduleCost M ≤
      (∑ i : Fin n, ∑ j : Fin n, D i j * dualAlphaS M i j) +
      (∑ i : Fin n, ∑ j : Fin n, D i j * dualAlphaR M i j) := by
    simp only [directScheduleCost, dualAlphaS, dualAlphaR,
      resSender_zero hM, resReceiver_zero hM]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j _
    calc
      ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * M s i j
        ≤ ∑ s : Fin T, (rowSum D i + colSum D j) * M s i j := by
          apply Finset.sum_le_sum; intro s _
          by_cases h0 : M s i j = 0
          · simp [h0]
          · have hpos : 0 < M s i j := lt_of_le_of_ne (hM.nonneg s i j) (Ne.symm h0)
            have hlt := step_lt_rowSum_add_colSum_sub hM hmax hpos
            choose k hk using hInt
            have hrow : rowSum D i = ((∑ j' : Fin n, k i j' : ℕ) : ℝ) := by
              simp [rowSum_eq_sum, hk]
            have hcol : colSum D j = ((∑ i' : Fin n, k i' j : ℕ) : ℝ) := by
              simp [colSum_eq_sum, hk]
            have hle_row : k i j ≤ ∑ j' : Fin n, k i j' :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            have hnat : rowSum D i + colSum D j - D i j =
                (((∑ j' : Fin n, k i j') + (∑ i' : Fin n, k i' j) - k i j : ℕ) : ℝ) := by
              rw [hrow, hcol, hk i j, Nat.cast_sub (le_trans hle_row (Nat.le_add_right _ _)),
                Nat.cast_add]
            rw [hnat] at hlt
            have hlt_nat : s.val < (∑ j' : Fin n, k i j') + (∑ i' : Fin n, k i' j) - k i j := by
              exact_mod_cast hlt
            have hle_real : ((s.val + 1 : ℕ) : ℝ) ≤ rowSum D i + colSum D j - D i j := by
              rw [hnat]
              exact_mod_cast hlt_nat
            have hDnn : 0 ≤ D i j := by rw [hk i j]; exact Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hpos)
      _ = (rowSum D i + colSum D j) * ∑ s : Fin T, M s i j := (Finset.mul_sum _ _ _).symm
      _ = D i j * rowSum D i + D i j * colSum D j := by rw [hM.covers i j]; ring
  have hbeta := sum_dualBeta_eq_half_costZero hT' M
  have hcost_le : directScheduleCostZero M ≤ directScheduleCost M := by
    rw [directScheduleCost_eq_zero_add_totalDemand hM]
    have hDnn : 0 ≤ totalDemand D :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        rw [← hM.covers i j]
        exact Finset.sum_nonneg fun s _ ↦ hM.nonneg s i j
    linarith
  rw [senderDualObj, receiverDualObj]
  linarith

end Papers.arxiv_2511_12854
