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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Indirect Coflow Scheduling: Integral Lower Bounds

Formalization of the lower bounds in Section 4 ("Integral Matching and Indirect Routing") of
Alexander Lindermayr, Kirk Pruhs, Andréa W. Richa, and Tegan Wilson,
*Indirect Coflow Scheduling* (`arXiv:2511.12854`, `main.tex` lines 973–1032, 1103–1237).

## Main results

- `makespan_ge_maxRowColSum_of_diag_zero`: any feasible routing for an off-diagonal demand
  matrix `D` has makespan at least `maxRowColSum D`.
- `uniform_sender_lower` and `uniform_large_B_lower`: Lemma at `main.tex` lines 973–976
  (lower bound `Ω(B)` for makespan and average completion time on uniform demands `B / n`).
- `uniform_small_B_lower`: Lemma `lem:indirect-small-B` (`main.tex` lines 991–994, 1022–1031),
  lower bound `Ω(log n)` for makespan and average completion time under integral routing.
- `uniform_mid_B_lower`: Lemma at `main.tex` lines 1103–1237, lower bound
  `Ω(B log n / log B)` for makespan and average completion time for `2 ≤ B ≤ n` under
  integral routing.
-/

public section

namespace Papers.arxiv_2511_12854

/-! ### Sender/Receiver Capacity Lower Bounds -/

/-- Helper: first physical step leaving `P.src` (defined when `P.src ≠ P.dst`). -/
private noncomputable def firstStepOpt {n T : ℕ} (P : TimePath n T) : Option (Fin T) :=
  if h : P.src ≠ P.dst then some (Classical.choose (timePath_exists_first_physEdge P h)) else none

private theorem firstStepOpt_spec {n T : ℕ} {P : TimePath n T} {s : Fin T}
    (h : firstStepOpt P = some s) :
    P.src ≠ P.dst ∧ s.val < P.completionTime ∧ ∃ b : Fin n, P.usesPhysEdge s P.src b := by
  unfold firstStepOpt at h
  by_cases hne : P.src ≠ P.dst
  · rw [dite_eq_left hne] at h
    cases h
    exact ⟨hne, Classical.choose_spec (timePath_exists_first_physEdge P hne)⟩
  · rw [dite_eq_right hne] at h
    cases h

/-- Helper: last physical step entering `P.dst` (defined when `P.src ≠ P.dst`). -/
private noncomputable def lastStepOpt {n T : ℕ} (P : TimePath n T) : Option (Fin T) :=
  if h : P.src ≠ P.dst then some (Classical.choose (timePath_exists_last_physEdge P h)) else none

private theorem lastStepOpt_spec {n T : ℕ} {P : TimePath n T} {s : Fin T}
    (h : lastStepOpt P = some s) :
    P.src ≠ P.dst ∧ s.val < P.completionTime ∧ ∃ a : Fin n, P.usesPhysEdge s a P.dst := by
  unfold lastStepOpt at h
  by_cases hne : P.src ≠ P.dst
  · rw [dite_eq_left hne] at h
    cases h
    exact ⟨hne, Classical.choose_spec (timePath_exists_last_physEdge P hne)⟩
  · rw [dite_eq_right hne] at h
    cases h

/-- Off-diagonal flow leaving `i` at first physical step `s` is at most `outPhysFlow f s i`. -/
private theorem sum_firstStep_le_outPhysFlow {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) (i : Fin n) (s : Fin T) :
    (∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s, f P) ≤
      outPhysFlow f s i := by
  classical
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
  rw [hrhs]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    rw [Finset.mem_filter] at hP ⊢
    rcases firstStepOpt_spec hP.2.2.2 with ⟨_, _, b, hb⟩
    exact ⟨Finset.mem_univ _, b, hP.2.1 ▸ hb⟩
  · intro P _ _; exact hf P

/-- Off-diagonal flow entering `j` at last physical step `s` is at most `inPhysFlow f s j`. -/
private theorem sum_lastStep_le_inPhysFlow {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) (j : Fin n) (s : Fin T) :
    (∑ P : TimePath n T with P.src ≠ j ∧ P.dst = j ∧ lastStepOpt P = some s, f P) ≤
      inPhysFlow f s j := by
  classical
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
  rw [hrhs]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro P hP
    rw [Finset.mem_filter] at hP ⊢
    rcases lastStepOpt_spec hP.2.2.2 with ⟨_, _, a, ha⟩
    exact ⟨Finset.mem_univ _, a, hP.2.2.1 ▸ ha⟩
  · intro P _ _; exact hf P

/-- Off-diagonal outgoing flow from `i` decomposes by `firstStepOpt`. -/
private theorem sum_firstStep_eq_offDiag_row {n T : ℕ} (f : TimePath n T → ℝ) (i : Fin n) :
    ∑ s : Fin T, (∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s, f P) =
      ∑ j : Fin n with j ≠ i, pairFlow f i j := by
  classical
  let proj : TimePath n T → Fin T := fun P ↦
    if h : P.src ≠ P.dst then Classical.choose (timePath_exists_first_physEdge P h) else P.arrival
  have hlhs :
      ∑ s : Fin T,
        (∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s, f P) =
      ∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i, f P := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun P : TimePath n T ↦ P.src = i ∧ P.dst ≠ i)
      (t := (Finset.univ : Finset (Fin T)))
      (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [proj, firstStepOpt]
    constructor
    · rintro ⟨hi, hj, hopt⟩
      have hne : P.src ≠ P.dst := hi.symm ▸ hj.symm
      rw [dite_eq_left hne] at hopt ⊢
      exact ⟨⟨hi, hj⟩, Option.some.inj hopt⟩
    · rintro ⟨⟨hi, hj⟩, hproj⟩
      have hne : P.src ≠ P.dst := hi.symm ▸ hj.symm
      rw [dite_eq_left hne] at hproj ⊢
      exact ⟨hi, hj, congrArg some hproj⟩
  have hrhs :
      ∑ j : Fin n with j ≠ i, pairFlow f i j =
      ∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i, f P := by
    simp only [pairFlow_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun P : TimePath n T ↦ P.src = i ∧ P.dst ≠ i)
      (t := Finset.univ.filter fun j : Fin n ↦ j ≠ i)
      (g := TimePath.dst) (fun P hP ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.2⟩)]
    apply Finset.sum_congr rfl; intro j hj
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    constructor
    · rintro ⟨hi, hdst⟩; exact ⟨⟨hi, hdst.symm ▸ hj⟩, hdst⟩
    · rintro ⟨⟨hi, _⟩, hdst⟩; exact ⟨hi, hdst⟩
  rw [hlhs, hrhs]

/-- Off-diagonal incoming flow into `j` decomposes by `lastStepOpt`. -/
private theorem sum_lastStep_eq_offDiag_col {n T : ℕ} (f : TimePath n T → ℝ) (j : Fin n) :
    ∑ s : Fin T, (∑ P : TimePath n T with P.src ≠ j ∧ P.dst = j ∧ lastStepOpt P = some s, f P) =
      ∑ i : Fin n with i ≠ j, pairFlow f i j := by
  classical
  let proj : TimePath n T → Fin T := fun P ↦
    if h : P.src ≠ P.dst then Classical.choose (timePath_exists_last_physEdge P h) else P.arrival
  have hlhs :
      ∑ s : Fin T,
        (∑ P : TimePath n T with P.src ≠ j ∧ P.dst = j ∧ lastStepOpt P = some s, f P) =
      ∑ P : TimePath n T with P.src ≠ j ∧ P.dst = j, f P := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun P : TimePath n T ↦ P.src ≠ j ∧ P.dst = j)
      (t := (Finset.univ : Finset (Fin T)))
      (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [proj, lastStepOpt]
    constructor
    · rintro ⟨hi, hj, hopt⟩
      have hne : P.src ≠ P.dst := hj.symm ▸ hi
      rw [dite_eq_left hne] at hopt ⊢
      exact ⟨⟨hi, hj⟩, Option.some.inj hopt⟩
    · rintro ⟨⟨hi, hj⟩, hproj⟩
      have hne : P.src ≠ P.dst := hj.symm ▸ hi
      rw [dite_eq_left hne] at hproj ⊢
      exact ⟨hi, hj, congrArg some hproj⟩
  have hrhs :
      ∑ i : Fin n with i ≠ j, pairFlow f i j =
      ∑ P : TimePath n T with P.src ≠ j ∧ P.dst = j, f P := by
    simp only [pairFlow_eq_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter fun P : TimePath n T ↦ P.src ≠ j ∧ P.dst = j)
      (t := Finset.univ.filter fun i : Fin n ↦ i ≠ j)
      (g := TimePath.src) (fun P hP ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2.1⟩)]
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr _ fun _ _ ↦ rfl
    ext P
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    constructor
    · rintro ⟨hsrc, hj⟩; exact ⟨⟨hsrc.symm ▸ hi, hj⟩, hsrc⟩
    · rintro ⟨⟨_, hj⟩, hsrc⟩; exact ⟨hsrc, hj⟩
  rw [hlhs, hrhs]

/-- For any demand matrix `D` with zero diagonal (`∀ i, D i i = 0`), every feasible routing
(even indirect fractional) has makespan `T ≥ maxRowColSum D`. -/
theorem makespan_ge_maxRowColSum_of_diag_zero {n T : ℕ} (hn : 0 < n)
    {D : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, D i i = 0)
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting D f) :
    maxRowColSum D ≤ (T : ℝ) := by
  rcases exists_rowSum_or_colSum_eq_maxRowColSum hn D with ⟨i, hi⟩ | ⟨j, hj⟩
  · rw [← hi]
    have hrow : rowSum D i = ∑ j : Fin n with j ≠ i, D i j := by
      rw [rowSum_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j ≠ i)]
      have h2 : ∑ j : Fin n with ¬ j ≠ i, D i j = D i i := by
        rw [Finset.sum_eq_single i]
        · intro j hj hne
          rw [Finset.mem_filter] at hj
          exact False.elim (hj.2 hne)
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_not.mpr rfl⟩))
      rw [h2, hdiag i, add_zero]
    rw [hrow]
    calc
      ∑ j : Fin n with j ≠ i, D i j
        ≤ ∑ j : Fin n with j ≠ i, pairFlow f i j :=
          Finset.sum_le_sum fun j _ ↦ hf.demand_sat i j
      _ = ∑ s : Fin T,
            (∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s, f P) :=
          (sum_firstStep_eq_offDiag_row f i).symm
      _ ≤ ∑ s : Fin T, outPhysFlow f s i :=
          Finset.sum_le_sum fun s _ ↦ sum_firstStep_le_outPhysFlow hf.nonneg i s
      _ ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hf.out_cap s i
      _ = (T : ℝ) := by simp
  · rw [← hj]
    have hcol : colSum D j = ∑ i : Fin n with i ≠ j, D i j := by
      rw [colSum_eq_sum,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i ≠ j)]
      have h2 : ∑ i : Fin n with ¬ i ≠ j, D i j = D j j := by
        rw [Finset.sum_eq_single j]
        · intro i hi hne
          rw [Finset.mem_filter] at hi
          exact False.elim (hi.2 hne)
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_not.mpr rfl⟩))
      rw [h2, hdiag j, add_zero]
    rw [hcol]
    calc
      ∑ i : Fin n with i ≠ j, D i j
        ≤ ∑ i : Fin n with i ≠ j, pairFlow f i j :=
          Finset.sum_le_sum fun i _ ↦ hf.demand_sat i j
      _ = ∑ s : Fin T,
            (∑ P : TimePath n T with P.src ≠ j ∧ P.dst = j ∧ lastStepOpt P = some s, f P) :=
          (sum_lastStep_eq_offDiag_col f j).symm
      _ ≤ ∑ s : Fin T, inPhysFlow f s j :=
          Finset.sum_le_sum fun s _ ↦ sum_lastStep_le_inPhysFlow hf.nonneg j s
      _ ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hf.in_cap s j
      _ = (T : ℝ) := by simp

/-- Elementary quadratic lower bound: if `0 ≤ x s ≤ 1` for all `s : Fin T`, then
`(1 / 2) * (∑ s, x s) ^ 2 ≤ ∑ s, (s.val + 1) * x s`. -/
private theorem half_sq_sum_le_weighted_sum :
    ∀ {T : ℕ} (x : Fin T → ℝ), (∀ s, 0 ≤ x s) → (∀ s, x s ≤ 1) →
      (1 / 2 : ℝ) * (∑ s : Fin T, x s) ^ 2 ≤
        ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * x s
  | 0, _, _, _ => by simp
  | T + 1, x, h0, h1 => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := half_sq_sum_le_weighted_sum (fun s : Fin T ↦ x s.castSucc)
      (fun s ↦ h0 _) (fun s ↦ h1 _)
    have hS_le : ∑ s : Fin T, x s.castSucc ≤ (T : ℝ) := by
      calc
        ∑ s : Fin T, x s.castSucc ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ h1 _
        _ = (T : ℝ) := by simp
    have ha0 : 0 ≤ x (Fin.last T) := h0 _
    have ha1 : x (Fin.last T) ≤ 1 := h1 _
    have hlast : ((Fin.last T).val + 1 : ℕ) = T + 1 := rfl
    simp only [Fin.val_castSucc, hlast, Nat.cast_add, Nat.cast_one] at ih ⊢
    nlinarith

/-- Sender-capacity lower bound for uniform demands `B / n` (`n ≥ 2, B > 0`):
any feasible routing (even indirect fractional) has makespan `≥ (1 / 2) * B` and
average completion time `≥ (1 / 8) * B`. -/
theorem uniform_sender_lower {n T : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting (uniformDemand n B) f) :
    (1 / 2 : ℝ) * B ≤ (T : ℝ) ∧
    (1 / 8 : ℝ) * B ≤ avgCompletionTime (uniformDemand n B) f := by
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hoff_sum : ∀ i : Fin n,
      (1 / 2 : ℝ) * B ≤ ∑ j : Fin n with j ≠ i, uniformDemand n B i j := by
    intro i
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j ≠ i).card = n - 1 := by
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ j ≠ i) = Finset.univ.erase i := by
        ext j; simp [Finset.mem_erase]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    rw [Finset.sum_congr rfl fun j _ ↦ uniformDemand_apply n B i j, Finset.sum_const,
      hcard, nsmul_eq_mul]
    have h2n : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - 1) := by omega
      exact_mod_cast this
    rw [mul_div_assoc', le_div_iff₀ hn_real]
    nlinarith
  have hrow_step : ∀ i : Fin n,
      (1 / 2 : ℝ) * B ≤
        ∑ s : Fin T,
          (∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s, f P) := by
    intro i
    rw [sum_firstStep_eq_offDiag_row f i]
    exact le_trans (hoff_sum i) (Finset.sum_le_sum fun j _ ↦ hf.demand_sat i j)
  have hT_ge : (1 / 2 : ℝ) * B ≤ (T : ℝ) := by
    let i₀ : Fin n := ⟨0, hn_pos⟩
    calc
      (1 / 2 : ℝ) * B
        ≤ ∑ s : Fin T,
            (∑ P : TimePath n T with P.src = i₀ ∧ P.dst ≠ i₀ ∧ firstStepOpt P = some s, f P) :=
          hrow_step i₀
      _ ≤ ∑ s : Fin T, outPhysFlow f s i₀ :=
          Finset.sum_le_sum fun s _ ↦ sum_firstStep_le_outPhysFlow hf.nonneg i₀ s
      _ ≤ ∑ _s : Fin T, (1 : ℝ) := Finset.sum_le_sum fun s _ ↦ hf.out_cap s i₀
      _ = (T : ℝ) := by simp
  refine ⟨hT_ge, ?_⟩
  have htot_i : ∀ i : Fin n,
      (1 / 8 : ℝ) * B ^ 2 ≤
        ∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i, (P.completionTime : ℝ) * f P := by
    intro i
    let x : Fin T → ℝ := fun s ↦
      ∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s, f P
    have hx0 : ∀ s, 0 ≤ x s := fun s ↦ Finset.sum_nonneg fun P _ ↦ hf.nonneg P
    have hx1 : ∀ s, x s ≤ 1 := fun s ↦
      le_trans (sum_firstStep_le_outPhysFlow hf.nonneg i s) (hf.out_cap s i)
    have hquad := half_sq_sum_le_weighted_sum x hx0 hx1
    have hS : (1 / 2 : ℝ) * B ≤ ∑ s : Fin T, x s := hrow_step i
    have hBsq : (1 / 8 : ℝ) * B ^ 2 ≤ (1 / 2 : ℝ) * (∑ s : Fin T, x s) ^ 2 := by nlinarith
    have hw : ∑ s : Fin T, ((s.val + 1 : ℕ) : ℝ) * x s ≤
        ∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i, (P.completionTime : ℝ) * f P := by
      classical
      let proj : TimePath n T → Fin T := fun P ↦
        if h : P.src ≠ P.dst then Classical.choose (timePath_exists_first_physEdge P h)
        else P.arrival
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun P : TimePath n T ↦ P.src = i ∧ P.dst ≠ i)
        (t := (Finset.univ : Finset (Fin T)))
        (g := proj) (fun _ _ ↦ Finset.mem_univ _)]
      apply Finset.sum_le_sum; intro s _
      dsimp only [x]
      rw [Finset.mul_sum]
      have hset :
          (Finset.univ.filter fun P : TimePath n T ↦
            P.src = i ∧ P.dst ≠ i ∧ firstStepOpt P = some s) =
          (Finset.univ.filter fun P : TimePath n T ↦ P.src = i ∧ P.dst ≠ i).filter
            fun P ↦ proj P = s := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [proj, firstStepOpt]
        constructor
        · rintro ⟨hi, hj, hopt⟩
          have hne : P.src ≠ P.dst := hi.symm ▸ hj.symm
          rw [dite_eq_left hne] at hopt ⊢
          exact ⟨⟨hi, hj⟩, Option.some.inj hopt⟩
        · rintro ⟨⟨hi, hj⟩, hproj⟩
          have hne : P.src ≠ P.dst := hi.symm ▸ hj.symm
          rw [dite_eq_left hne] at hproj ⊢
          exact ⟨hi, hj, congrArg some hproj⟩
      rw [hset]
      apply Finset.sum_le_sum; intro P hP
      rw [Finset.mem_filter, Finset.mem_filter] at hP
      have hne : P.src ≠ P.dst := hP.1.2.1.symm ▸ hP.1.2.2.symm
      have hs_eq : Classical.choose (timePath_exists_first_physEdge P hne) = s := by
        simpa [proj, hne] using hP.2
      have hlt : s.val < P.completionTime :=
        hs_eq ▸ (Classical.choose_spec (timePath_exists_first_physEdge P hne)).1
      have hle : ((s.val + 1 : ℕ) : ℝ) ≤ (P.completionTime : ℝ) := by exact_mod_cast hlt
      exact mul_le_mul_of_nonneg_right hle (hf.nonneg P)
    linarith
  have htot : (1 / 8 : ℝ) * (n : ℝ) * B ^ 2 ≤ totalCompletionTime f := by
    calc
      (1 / 8 : ℝ) * (n : ℝ) * B ^ 2
        = ∑ _i : Fin n, (1 / 8 : ℝ) * B ^ 2 := by simp; ring
      _ ≤ ∑ i : Fin n,
            ∑ P : TimePath n T with P.src = i ∧ P.dst ≠ i, (P.completionTime : ℝ) * f P :=
          Finset.sum_le_sum fun i _ ↦ htot_i i
      _ = ∑ P : TimePath n T with P.src ≠ P.dst, (P.completionTime : ℝ) * f P := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter fun P : TimePath n T ↦ P.src ≠ P.dst)
            (t := (Finset.univ : Finset (Fin n)))
            (g := TimePath.src) (fun _ _ ↦ Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr _ fun _ _ ↦ rfl
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hi, hne⟩; exact ⟨hi.symm ▸ hne.symm, hi⟩
          · rintro ⟨hne, hi⟩; exact ⟨hi, hi.symm ▸ hne.symm⟩
      _ ≤ totalCompletionTime f := by
          rw [totalCompletionTime_eq_sum]
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro P _ _
          exact mul_nonneg (Nat.cast_nonneg _) (hf.nonneg P)
  rw [avgCompletionTime_eq_div, totalDemand_uniformDemand hn_pos B,
    le_div_iff₀ (mul_pos hn_real hB)]
  linarith

/-- Lemma at `main.tex` lines 973–976 (lower bound part):
for `2 ≤ n` and `B > n`, every indirect integral routing for uniform demands `B / n`
has makespan `≥ (1 / 2) * B` and average completion time `≥ (1 / 8) * B`. -/
theorem uniform_large_B_lower {n T : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : (n : ℝ) < B)
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting (uniformDemand n B) f) :
    (1 / 2 : ℝ) * B ≤ (T : ℝ) ∧
    (1 / 8 : ℝ) * B ≤ avgCompletionTime (uniformDemand n B) f := by
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.cast_nonneg n) hB
  exact uniform_sender_lower hn hBpos hf

/-! ### Integral Path Counting and Cutoff Lower Bound Framework -/

/-- Deterministic trace along a connection schedule `M` starting at node `u` for `k` steps,
taking the physical edge of `M` at step `s` iff `s ∈ S` (when `s < T`). -/
private def traceNode {n T : ℕ} (M : ConnectionSchedule n T) (u : Fin n)
    (L : ℕ) (S : Finset (Fin L)) : (k : ℕ) → k ≤ L → Fin n
  | 0, _ => u
  | k + 1, hk =>
    let cur := traceNode M u L S k (Nat.le_of_succ_le hk)
    if _ : (⟨k, hk⟩ : Fin L) ∈ S then
      if hkT : k < T then
        match (M ⟨k, hkT⟩).outEdge cur with
        | some nxt => nxt
        | none => cur
      else cur
    else cur

/-- Any positive-flow path `P` supported on `M` with `P.src = u` and `P.completionTime ≤ L`
ends at `traceNode M u L (physStepSet P) L le_rfl`. -/
private theorem traceNode_eq_dst_of_usesSchedule {n T : ℕ} {f : TimePath n T → ℝ}
    {M : ConnectionSchedule n T} (hM : UsesSchedule f M)
    {P : TimePath n T} (hP : 0 < f P) {L : ℕ} (hPL : P.completionTime ≤ L) :
    let S : Finset (Fin L) := Finset.univ.filter fun s : Fin L ↦
      ∃ hs : s.val < T, P.isPhysStep ⟨s.val, hs⟩
    traceNode M P.src L S L le_rfl = P.dst ∧ S.card = P.physEdgeCount := by
  intro S
  have hinv : ∀ (k : ℕ) (hk : k ≤ L),
      traceNode M P.src L S k hk =
        if hkc : k ≤ P.completionTime then P.nodeAt k hkc else P.dst := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [traceNode]
    | succ k ih =>
      intro hk
      have hk' : k ≤ L := Nat.le_of_succ_le hk
      have ih' := ih hk'
      simp only [traceNode, ih']
      by_cases hkc : k + 1 ≤ P.completionTime
      · have hk_lt : k < P.completionTime := hkc
        have hk_le : k ≤ P.completionTime := le_of_lt hk_lt
        have hkT : k < T := lt_of_lt_of_le hk_lt P.completionTime_le
        rw [dite_eq_left hk_le, dite_eq_left hkc]
        by_cases hstep : P.nodeAt k hk_le = P.nodeAt (k + 1) hk_lt
        · have hnotmem : (⟨k, hk⟩ : Fin L) ∉ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
              TimePath.isPhysStep_iff_nodeAt_ne]
            rintro ⟨_, _, hne⟩
            exact hne hstep
          rw [dite_eq_right hnotmem]
          exact hstep
        · have hmem : (⟨k, hk⟩ : Fin L) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
              TimePath.isPhysStep_iff_nodeAt_ne]
            exact ⟨hkT, hk_lt, hstep⟩
          have hedge : P.usesPhysEdge ⟨k, hkT⟩ (P.nodeAt k hk_le) (P.nodeAt (k + 1) hk_lt) :=
            ⟨hstep, hk_lt, rfl, rfl⟩
          have hout := hM P hP ⟨k, hkT⟩ _ _ hedge
          rw [dite_eq_left hmem, dite_eq_left hkT, hout]
      · have hnotmem : (⟨k, hk⟩ : Fin L) ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
            TimePath.isPhysStep_iff_nodeAt_ne]
          rintro ⟨_, hlt, _⟩
          omega
        rw [dite_eq_right hnotmem, dite_eq_right hkc]
        by_cases hk_le : k ≤ P.completionTime
        · have heq : k = P.completionTime := by omega
          rw [dite_eq_left hk_le]
          simpa [TimePath.nodeAt_eq_nodes, TimePath.dst_eq_last, Fin.last] using
            congrArg P.nodes (Fin.ext heq)
        · rw [dite_eq_right hk_le]
  have hend : traceNode M P.src L S L le_rfl = P.dst := by
    rw [hinv L le_rfl]
    by_cases h : L ≤ P.completionTime
    · have heq : L = P.completionTime := le_antisymm h hPL
      rw [dite_eq_left h]
      simpa [TimePath.nodeAt_eq_nodes, TimePath.dst_eq_last, Fin.last] using
        congrArg P.nodes (Fin.ext heq)
    · rw [dite_eq_right h]
  have hcard : S.card = P.physEdgeCount := by
    rw [TimePath.physEdgeCount_eq_card]
    refine Finset.card_bij (fun (s : Fin L) (hs : s ∈ S) ↦
        ⟨s.val, ((Finset.mem_filter.mp hs).2).choose⟩) ?_ ?_ ?_
    · intro s hs
      have hspec := ((Finset.mem_filter.mp hs).2).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec⟩
    · intro s₁ _ s₂ _ heq
      exact Fin.ext (congrArg (Fin.val : Fin T → ℕ) heq)
    · intro r hr
      rw [Finset.mem_filter] at hr
      rcases hr.2 with ⟨hlt, hne⟩
      have hrL : r.val < L := lt_of_lt_of_le hlt hPL
      refine ⟨⟨r.val, hrL⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r.isLt, hlt, hne⟩⟩
  exact ⟨hend, hcard⟩

/-- Under an integral routing `f`, the number of destinations `v` reachable from source `u`
by a positive-flow path of length `≤ L` using at most `h` physical edges is at most
`∑ i ∈ Finset.range (h + 1), L.choose i`. -/
theorem card_reachable_le_sum_choose {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) (hint : IsIntegral f) (u : Fin n) (L h : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦
      ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
        P.completionTime ≤ L ∧ P.physEdgeCount ≤ h).card ≤
      ∑ i ∈ Finset.range (h + 1), L.choose i := by
  classical
  rcases exists_connectionSchedule_of_isIntegral hf hint with ⟨M, hM⟩
  let dom : Finset (Finset (Fin L)) :=
    Finset.univ.filter fun S : Finset (Fin L) ↦ S.card ≤ h
  have hsub :
      (Finset.univ.filter fun v : Fin n ↦
        ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
          P.completionTime ≤ L ∧ P.physEdgeCount ≤ h) ⊆
      dom.image (fun S ↦ traceNode M u L S L le_rfl) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rcases hv.2 with ⟨P, hPpos, rfl, rfl, hPL, hPh⟩
    rcases traceNode_eq_dst_of_usesSchedule hM hPpos hPL with ⟨hdst, hcard⟩
    rw [Finset.mem_image]
    refine ⟨Finset.univ.filter fun s : Fin L ↦ ∃ hs : s.val < T, P.isPhysStep ⟨s.val, hs⟩, ?_,
      hdst⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hcard ▸ hPh⟩
  have hdom_card : dom.card = ∑ i ∈ Finset.range (h + 1), L.choose i := by
    have hdisj : dom = (Finset.range (h + 1)).biUnion
        (fun i ↦ Finset.powersetCard i (Finset.univ : Finset (Fin L))) := by
      ext S
      simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hdisj, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro i _
      rw [Finset.card_powersetCard, Finset.card_fin]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hSi hSj
      rw [Finset.mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2)
  calc
    (Finset.univ.filter fun v : Fin n ↦
        ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
          P.completionTime ≤ L ∧ P.physEdgeCount ≤ h).card
      ≤ (dom.image (fun S ↦ traceNode M u L S L le_rfl)).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = ∑ i ∈ Finset.range (h + 1), L.choose i := hdom_card

/-- Special case: the number of destinations reachable from `u` within makespan `L`
under an integral routing is at most `2 ^ L`. -/
theorem card_reachable_le_two_pow {n T : ℕ} {f : TimePath n T → ℝ}
    (hf : ∀ P, 0 ≤ f P) (hint : IsIntegral f) (u : Fin n) (L : ℕ) :
    (Finset.univ.filter fun v : Fin n ↦
      ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L).card ≤
      2 ^ L := by
  have hle :
      (Finset.univ.filter fun v : Fin n ↦
        ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L).card ≤
      (Finset.univ.filter fun v : Fin n ↦
        ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
          P.completionTime ≤ L ∧ P.physEdgeCount ≤ L).card := by
    apply Finset.card_le_card
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    rcases hv.2 with ⟨P, hP, hu, hv', hPL⟩
    refine ⟨Finset.mem_univ _, P, hP, hu, hv', hPL, ?_⟩
    rw [TimePath.physEdgeCount_eq_card]
    have hsub : (Finset.univ.filter fun s : Fin T ↦ P.isPhysStep s).image Fin.val ⊆
        Finset.range L := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨s, hs, rfl⟩
      rw [Finset.mem_filter] at hs
      exact Finset.mem_range.mpr (lt_of_lt_of_le hs.2.choose hPL)
    calc
      (Finset.univ.filter fun s : Fin T ↦ P.isPhysStep s).card
        = ((Finset.univ.filter fun s : Fin T ↦ P.isPhysStep s).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range L).card := Finset.card_le_card hsub
      _ = L := Finset.card_range L
  calc
    _ ≤ ∑ i ∈ Finset.range (L + 1), L.choose i :=
        le_trans hle (card_reachable_le_sum_choose hf hint u L L)
    _ = 2 ^ L := Nat.sum_range_choose L

/-- Unified cutoff lemma: for uniform demands `B / n` (`0 < n, 0 < B`), if the clamped flow
completing by time `L` sums to at most `(1 / 2) * n * B`, then both `L + 1 ≤ T` and
`(L + 1) / 2 ≤ avgCompletionTime (uniformDemand n B) f`. -/
private theorem lower_of_early_flow_bound {n T : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 < B)
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting (uniformDemand n B) f) (L : ℕ)
    (hearly : ∑ u : Fin n, ∑ v : Fin n,
        min (B / (n : ℝ))
          (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) ≤
      (1 / 2 : ℝ) * ((n : ℝ) * B)) :
    ((L + 1 : ℕ) : ℝ) ≤ (T : ℝ) ∧
    ((L + 1 : ℕ) : ℝ) / 2 ≤ avgCompletionTime (uniformDemand n B) f := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hDtot : totalDemand (uniformDemand n B) = (n : ℝ) * B :=
    totalDemand_uniformDemand hn B
  have hT_gt : L < T := by
    by_contra hle
    have hTL : T ≤ L := Nat.not_lt.mp hle
    have heq : ∀ u v : Fin n,
        min (B / (n : ℝ))
          (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) =
        B / (n : ℝ) := by
      intro u v
      apply min_eq_left
      have hfilt :
          (Finset.univ.filter fun P : TimePath n T ↦
            P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L) =
          Finset.univ.filter fun P : TimePath n T ↦ P.src = u ∧ P.dst = v := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b, _⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨a, b, le_trans P.completionTime_le hTL⟩⟩
      rw [hfilt]
      simpa only [uniformDemand_apply, pairFlow_eq_sum] using hf.demand_sat u v
    have hsum :
        ∑ u : Fin n, ∑ v : Fin n,
          min (B / (n : ℝ))
            (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) =
        (n : ℝ) * B := by
      simp only [heq]
      rw [← hDtot, totalDemand_eq_sum]
      simp only [uniformDemand_apply]
    have hnB : 0 < (n : ℝ) * B := mul_pos hn_real hB
    linarith
  have hlate :
      ((L + 1 : ℕ) : ℝ) * ((n : ℝ) * B -
        ∑ u : Fin n, ∑ v : Fin n,
          min (B / (n : ℝ))
            (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P)) ≤
      totalCompletionTime f := by
    have hpair_late : ∀ u v : Fin n,
        ((L + 1 : ℕ) : ℝ) * (B / (n : ℝ) -
          min (B / (n : ℝ))
            (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P)) ≤
        ∑ P : TimePath n T with P.src = u ∧ P.dst = v, (P.completionTime : ℝ) * f P := by
      intro u v
      set F_le := ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P
      set F_gt := ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ ¬ P.completionTime ≤ L, f P
      have hsplit : pairFlow f u v = F_le + F_gt := by
        rw [pairFlow_eq_sum]
        have := (Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun P : TimePath n T ↦ P.src = u ∧ P.dst = v)
          (fun P : TimePath n T ↦ P.completionTime ≤ L) f).symm
        rw [this]
        congr 1 <;> apply Finset.sum_congr _ fun _ _ ↦ rfl <;> ext P <;> simp [and_assoc]
      have hFgt_ge : B / (n : ℝ) - min (B / (n : ℝ)) F_le ≤ F_gt := by
        have hsat : B / (n : ℝ) ≤ F_le + F_gt := by
          rw [← hsplit]
          simpa only [uniformDemand_apply] using hf.demand_sat u v
        have hFgt_nn : 0 ≤ F_gt := Finset.sum_nonneg fun P _ ↦ hf.nonneg P
        rcases min_choice (B / (n : ℝ)) F_le with h | h <;> linarith
      calc
        ((L + 1 : ℕ) : ℝ) * (B / (n : ℝ) - min (B / (n : ℝ)) F_le)
          ≤ ((L + 1 : ℕ) : ℝ) * F_gt :=
            mul_le_mul_of_nonneg_left hFgt_ge (Nat.cast_nonneg _)
        _ = ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ ¬ P.completionTime ≤ L,
              ((L + 1 : ℕ) : ℝ) * f P := Finset.mul_sum _ _ _
        _ ≤ ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ ¬ P.completionTime ≤ L,
              (P.completionTime : ℝ) * f P := by
            apply Finset.sum_le_sum; intro P hP
            rw [Finset.mem_filter] at hP
            have hlt : L + 1 ≤ P.completionTime := Nat.lt_of_not_ge hP.2.2.2
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlt) (hf.nonneg P)
        _ ≤ ∑ P : TimePath n T with P.src = u ∧ P.dst = v, (P.completionTime : ℝ) * f P := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro P hP
              rw [Finset.mem_filter] at hP ⊢
              exact ⟨Finset.mem_univ _, hP.2.1, hP.2.2.1⟩
            · intro P _ _
              exact mul_nonneg (Nat.cast_nonneg _) (hf.nonneg P)
    have hsum_all :
        ∑ u : Fin n, ∑ v : Fin n,
          ∑ P : TimePath n T with P.src = u ∧ P.dst = v, (P.completionTime : ℝ) * f P =
        totalCompletionTime f := by
      simpa [pairFlow_eq_sum, totalCompletionTime_eq_sum] using
        sum_pairFlow_eq_sum (fun P : TimePath n T ↦ (P.completionTime : ℝ) * f P)
    calc
      ((L + 1 : ℕ) : ℝ) * ((n : ℝ) * B -
          ∑ u : Fin n, ∑ v : Fin n,
            min (B / (n : ℝ))
              (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P))
        = ∑ u : Fin n, ∑ v : Fin n, ((L + 1 : ℕ) : ℝ) * (B / (n : ℝ) -
            min (B / (n : ℝ))
              (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P)) := by
          rw [← hDtot, totalDemand_eq_sum]
          simp only [uniformDemand_apply, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ u : Fin n, ∑ v : Fin n,
            ∑ P : TimePath n T with P.src = u ∧ P.dst = v, (P.completionTime : ℝ) * f P :=
          Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair_late u v
      _ = totalCompletionTime f := hsum_all
  refine ⟨by exact_mod_cast hT_gt, ?_⟩
  rw [avgCompletionTime_eq_div, hDtot, le_div_iff₀ (mul_pos hn_real hB)]
  nlinarith

/-! ### Lemma `lem:indirect-small-B` Lower Bound (`Ω(log n)`) -/

/-- Lemma `lem:indirect-small-B` (`main.tex` lines 991–994, 1022–1031), lower bound part:
for `2 ≤ n` and `0 < B`, every feasible indirect integral routing for uniform demands `B / n`
has makespan `≥ log₂ n` and average completion time `≥ (1 / 4) * log₂ n`. -/
theorem uniform_small_B_lower {n T : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB : 0 < B)
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting (uniformDemand n B) f)
    (hint : IsIntegral f) :
    Real.logb 2 (n : ℝ) ≤ (T : ℝ) ∧
    (1 / 4 : ℝ) * Real.logb 2 (n : ℝ) ≤ avgCompletionTime (uniformDemand n B) f := by
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT_pow : n ≤ 2 ^ T := by
    let u₀ : Fin n := ⟨0, hn_pos⟩
    have hall : (Finset.univ.filter fun v : Fin n ↦
        ∃ P : TimePath n T, 0 < f P ∧ P.src = u₀ ∧ P.dst = v ∧ P.completionTime ≤ T) =
        Finset.univ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hpos : 0 < pairFlow f u₀ v :=
        lt_of_lt_of_le (div_pos hB hn_real)
          (by simpa only [uniformDemand_apply] using hf.demand_sat u₀ v)
      have hex : ∃ P ∈ Finset.univ.filter fun P : TimePath n T ↦ P.src = u₀ ∧ P.dst = v,
          0 < f P := by
        by_contra hno
        push Not at hno
        have h0 : pairFlow f u₀ v ≤ 0 :=
          Finset.sum_nonpos fun P hP ↦ hno P hP
        linarith
      rcases hex with ⟨P, hPmem, hPpos⟩
      rw [Finset.mem_filter] at hPmem
      exact ⟨P, hPpos, hPmem.2.1, hPmem.2.2, P.completionTime_le⟩
    have hcard := card_reachable_le_two_pow hf.nonneg hint u₀ T
    rw [hall, Finset.card_fin] at hcard
    exact hcard
  have hT_log : Real.logb 2 (n : ℝ) ≤ (T : ℝ) := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hpow_real : (n : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast hT_pow
    have hlog := Real.log_le_log hn_real hpow_real
    rw [Real.log_pow] at hlog
    linarith
  refine ⟨hT_log, ?_⟩
  by_cases hn4 : n < 4
  · have havg1 : (1 : ℝ) ≤ avgCompletionTime (uniformDemand n B) f := by
      rw [avgCompletionTime_eq_div,
        le_div_iff₀ (by rw [totalDemand_uniformDemand hn_pos]; positivity), one_mul]
      exact totalDemand_le_totalCompletionTime hf
    have hlog_le : Real.logb 2 (n : ℝ) ≤ 2 := by
      rw [Real.logb, div_le_iff₀ hlog2_pos]
      have h4 : (n : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by
        have : n ≤ 4 := by omega
        norm_num
        exact_mod_cast this
      have hlog := Real.log_le_log hn_real h4
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    linarith
  · have hn_ge4 : 4 ≤ n := Nat.not_lt.mp hn4
    let L := Nat.log 2 (n / 2)
    have h2L_le : 2 ^ L ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
    have hn_lt : n / 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (n / 2)
    have hearly : ∑ u : Fin n, ∑ v : Fin n,
        min (B / (n : ℝ))
          (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) ≤
        (1 / 2 : ℝ) * ((n : ℝ) * B) := by
      have hu_bound : ∀ u : Fin n,
          ∑ v : Fin n,
            min (B / (n : ℝ))
              (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) ≤
          (1 / 2 : ℝ) * B := by
        intro u
        let R := Finset.univ.filter fun v : Fin n ↦
          ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L
        have hsub :
            ∑ v : Fin n,
              min (B / (n : ℝ))
                (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) =
            ∑ v ∈ R,
              min (B / (n : ℝ))
                (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro v _ hvnot
          have hzero :
              ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P = 0 := by
            apply Finset.sum_eq_zero; intro P hP
            rw [Finset.mem_filter] at hP
            by_contra hnz
            apply hvnot
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, P, lt_of_le_of_ne (hf.nonneg P) (Ne.symm hnz),
              hP.2.1, hP.2.2.1, hP.2.2.2⟩
          rw [hzero, min_eq_right (le_of_lt (div_pos hB hn_real))]
        rw [hsub]
        have hRcard : (R.card : ℝ) ≤ (n : ℝ) / 2 := by
          have h1 : R.card ≤ 2 ^ L := card_reachable_le_two_pow hf.nonneg hint u L
          have h2 : 2 * R.card ≤ n := by omega
          have h3 : 2 * (R.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
          linarith
        calc
          ∑ v ∈ R,
              min (B / (n : ℝ))
                (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P)
            ≤ ∑ _v ∈ R, (B / (n : ℝ)) := Finset.sum_le_sum fun v _ ↦ min_le_left _ _
          _ = (R.card : ℝ) * (B / (n : ℝ)) := by simp
          _ ≤ ((n : ℝ) / 2) * (B / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right hRcard (le_of_lt (div_pos hB hn_real))
          _ = (1 / 2 : ℝ) * B := by field_simp
      calc
        ∑ u : Fin n, ∑ v : Fin n,
            min (B / (n : ℝ))
              (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P)
          ≤ ∑ _u : Fin n, (1 / 2 : ℝ) * B := Finset.sum_le_sum fun u _ ↦ hu_bound u
        _ = (1 / 2 : ℝ) * ((n : ℝ) * B) := by simp; ring
    have hcut := (lower_of_early_flow_bound hn_pos hB hf L hearly).2
    have hL1_ge : (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
      have hn_le_pow : n ≤ 2 ^ (L + 2) := by
        have h1 : n ≤ 2 * (n / 2) + 1 := by omega
        have h2 : 2 * (n / 2) + 1 ≤ 2 * (2 ^ (L + 1)) := by omega
        have h3 : 2 * 2 ^ (L + 1) = 2 ^ (L + 2) := by ring
        omega
      have hlog_le : Real.logb 2 (n : ℝ) ≤ ((L + 2 : ℕ) : ℝ) := by
        rw [Real.logb, div_le_iff₀ hlog2_pos]
        have hreal : (n : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by exact_mod_cast hn_le_pow
        have hlog := Real.log_le_log hn_real hreal
        rw [Real.log_pow] at hlog
        linarith
      have hL1 : 1 ≤ L := by
        have h2 : 2 ≤ n / 2 := by omega
        exact Nat.le_log_of_pow_le (by omega) h2
      have hL1_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      push_cast at hlog_le ⊢
      linarith
    linarith

/-! ### Binomial Tail Bound and Lemma at `main.tex` Lines 1103–1237 (`Ω(B log n / log B)`) -/

/-- Binomial tail bound: if `3 * k ≤ L`, then
`∑ i ∈ Finset.range (k + 1), L.choose i ≤ 2 * L.choose k`. -/
private theorem sum_choose_le_two_mul_choose {L : ℕ} :
    ∀ k : ℕ, 3 * k ≤ L → ∑ i ∈ Finset.range (k + 1), L.choose i ≤ 2 * L.choose k
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.sum_range_succ]
    have ih := sum_choose_le_two_mul_choose (L := L) k (by omega)
    have hratio : 2 * L.choose k ≤ L.choose (k + 1) := by
      have hident : L.choose (k + 1) * (k + 1) = L.choose k * (L - k) := by
        have h1 := Nat.choose_succ_right_eq L k
        linarith
      have h2k : 2 * (k + 1) ≤ L - k := by omega
      have hmul : 2 * L.choose k * (k + 1) ≤ L.choose (k + 1) * (k + 1) := by
        calc
          2 * L.choose k * (k + 1) = L.choose k * (2 * (k + 1)) := by ring
          _ ≤ L.choose k * (L - k) := Nat.mul_le_mul_left _ h2k
          _ = L.choose (k + 1) * (k + 1) := hident.symm
      exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
    omega

/-- Elementary upper bound `(L.choose h : ℝ) ≤ (3 * (L : ℝ) / (h : ℝ)) ^ h` for `1 ≤ h`. -/
private theorem choose_le_three_mul_div_pow {L h : ℕ} (hh : 1 ≤ h) :
    (L.choose h : ℝ) ≤ (3 * (L : ℝ) / (h : ℝ)) ^ h := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hfact_pos : (0 : ℝ) < (Nat.factorial h : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos h)
  have hdesc : L.choose h * Nat.factorial h ≤ L ^ h := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow L h
  have hdesc_r : (L.choose h : ℝ) * (Nat.factorial h : ℝ) ≤ (L : ℝ) ^ h := by
    exact_mod_cast hdesc
  have hexp_le : (h : ℝ) ^ h / (Nat.factorial h : ℝ) ≤ (3 : ℝ) ^ h := by
    calc
      (h : ℝ) ^ h / (Nat.factorial h : ℝ) ≤ Real.exp (h : ℝ) :=
        Real.pow_div_factorial_le_exp (h : ℝ) (Nat.cast_nonneg h) h
      _ = (Real.exp 1) ^ h := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (3 : ℝ) ^ h := by
        apply pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1))
        linarith [Real.exp_one_lt_d9]
  have hfact_ge : (h : ℝ) ^ h / (3 : ℝ) ^ h ≤ (Nat.factorial h : ℝ) := by
    rw [div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) h)]
    have h1 := (div_le_iff₀ hfact_pos).mp hexp_le
    linarith
  rw [div_pow, mul_pow, le_div_iff₀ (pow_pos hh_pos h)]
  have h1 : (L.choose h : ℝ) * (h : ℝ) ^ h ≤
      (3 : ℝ) ^ h * ((L.choose h : ℝ) * (Nat.factorial h : ℝ)) := by
    have h2 : (h : ℝ) ^ h ≤ (3 : ℝ) ^ h * (Nat.factorial h : ℝ) := by
      have := (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 3) h)).mp hfact_ge
      linarith
    have hch_nn : 0 ≤ (L.choose h : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h2 : (3 : ℝ) ^ h * ((L.choose h : ℝ) * (Nat.factorial h : ℝ)) ≤ (3 : ℝ) ^ h * (L : ℝ) ^ h :=
    mul_le_mul_of_nonneg_left hdesc_r (pow_nonneg (by norm_num) h)
  linarith

/-- Lemma at `main.tex` lines 1103–1237 (generalized to all `2 ≤ B`, including `2 ≤ B ≤ n`):
for `2 ≤ n` and `2 ≤ B`, every feasible indirect integral routing for uniform demands `B / n`
has makespan `≥ (1 / 144) * (B * log₂ n / log₂ B)` and average completion time
`≥ (1 / 288) * (B * log₂ n / log₂ B)`. -/
theorem uniform_mid_B_lower {n T : ℕ} (hn : 2 ≤ n) {B : ℝ} (hB2 : 2 ≤ B)
    {f : TimePath n T → ℝ} (hf : IsFeasibleRouting (uniformDemand n B) f)
    (hint : IsIntegral f) :
    (1 / 144 : ℝ) * (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) ≤ (T : ℝ) ∧
    (1 / 288 : ℝ) * (B * Real.logb 2 (n : ℝ) / Real.logb 2 B) ≤
      avgCompletionTime (uniformDemand n B) f := by
  have hn_pos : 0 < n := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hB_pos : 0 < B := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogB_ge1 : 1 ≤ Real.logb 2 B := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) hB2
  have hlogB_pos : 0 < Real.logb 2 B := by linarith
  set q := Real.logb 2 (n : ℝ) / Real.logb 2 B
  have hq_nn : 0 ≤ q :=
    div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n)))
      (le_of_lt hlogB_pos)
  by_cases hq6 : q < 6
  · have hsend := uniform_sender_lower hn hB_pos hf
    have hmul : B * Real.logb 2 (n : ℝ) / Real.logb 2 B = B * q := by
      simp only [q, mul_div_assoc]
    rw [hmul]
    constructor <;> nlinarith
  · have hq_ge6 : 6 ≤ q := not_lt.mp hq6
    set d : ℝ := q / 6
    have hd_ge1 : 1 ≤ d := by dsimp only [d]; linarith
    have hd_pos : 0 < d := by linarith
    have hlogn_ge6 : 6 ≤ Real.logb 2 (n : ℝ) := by
      have h1 : 6 * Real.logb 2 B ≤ Real.logb 2 (n : ℝ) := (le_div_iff₀ hlogB_pos).mp hq_ge6
      nlinarith
    have hn_ge64 : 64 ≤ n := by
      have h6 : Real.log ((2 : ℝ) ^ (6 : ℕ)) ≤ Real.log (n : ℝ) := by
        rw [Real.log_pow]
        have := (le_div_iff₀ hlog2_pos).mp hlogn_ge6
        push_cast; linarith
      have h64_r : (64 : ℝ) ≤ (n : ℝ) := by
        have hle := (Real.log_le_log_iff (by positivity) hn_real).mp h6
        have h26 : ((2 : ℝ) ^ (6 : ℕ)) = 64 := by norm_num
        linarith
      exact_mod_cast h64_r
    let h : ℕ := Nat.floor d
    have hh_ge1 : 1 ≤ h := Nat.le_floor (by exact_mod_cast hd_ge1)
    have hh_le_d : (h : ℝ) ≤ d := Nat.floor_le (le_of_lt hd_pos)
    have hd_lt_h1 : d < (h : ℝ) + 1 := Nat.lt_floor_add_one d
    have hh_ge_half_d : d / 2 ≤ (h : ℝ) := by
      have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh_ge1
      linarith
    let L : ℕ := Nat.floor (B * d / 24)
    have hL_le : (L : ℝ) ≤ B * d / 24 := Nat.floor_le (by positivity)
    have hL1_gt : B * d / 24 < ((L + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (B * d / 24)
    -- Bound short-hop reachable destinations per source by n / 4.
    have hshort_card : ∀ u : Fin n,
        ((Finset.univ.filter fun v : Fin n ↦
          ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
            P.completionTime ≤ L ∧ P.physEdgeCount ≤ h).card : ℝ) ≤ (n : ℝ) / 4 := by
      intro u
      have hcard_nat := card_reachable_le_sum_choose hf.nonneg hint u L h
      have hcard_r :
          ((Finset.univ.filter fun v : Fin n ↦
            ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
              P.completionTime ≤ L ∧ P.physEdgeCount ≤ h).card : ℝ) ≤
          (∑ i ∈ Finset.range (h + 1), L.choose i : ℕ) := by
        exact_mod_cast hcard_nat
      refine le_trans hcard_r ?_
      by_cases hL3h : L < 3 * h
      · have hsum_le_pow : ∑ i ∈ Finset.range (h + 1), L.choose i ≤ 2 ^ L := by
          by_cases hhL : h ≤ L
          · calc
              ∑ i ∈ Finset.range (h + 1), L.choose i
                ≤ ∑ i ∈ Finset.range (L + 1), L.choose i :=
                  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hhL))
              _ = 2 ^ L := Nat.sum_range_choose L
          · have hsplit : Finset.range (h + 1) =
                Finset.range (L + 1) ∪ (Finset.range (h + 1) \ Finset.range (L + 1)) :=
              (Finset.union_sdiff_of_subset (Finset.range_mono (by omega))).symm
            rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
            have hzero : ∑ i ∈ Finset.range (h + 1) \ Finset.range (L + 1), L.choose i = 0 := by
              apply Finset.sum_eq_zero; intro i hi
              rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
              exact Nat.choose_eq_zero_of_lt (by omega)
            rw [hzero, add_zero, Nat.sum_range_choose]
        have hpow_le : ((2 ^ L : ℕ) : ℝ) ≤ (n : ℝ) / 4 := by
          have hL_lt_3d : (L : ℝ) ≤ 3 * d := by
            have : (L : ℝ) ≤ (3 * h : ℕ) := by exact_mod_cast (le_of_lt hL3h)
            push_cast at this
            linarith
          have h3d_le : 3 * d ≤ Real.logb 2 (n : ℝ) / 2 := by
            have hq_le : q ≤ Real.logb 2 (n : ℝ) := by
              rw [div_le_iff₀ hlogB_pos]
              have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
              nlinarith
            dsimp only [d]
            linarith
          have hlog_pow : Real.log ((2 : ℝ) ^ L) ≤ Real.log ((n : ℝ) / 4) := by
            have hlog_n4 : Real.log ((n : ℝ) / 4) = Real.log (n : ℝ) - 2 * Real.log 2 := by
              rw [Real.log_div (ne_of_gt hn_real) (by norm_num)]
              have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              rw [h4, Real.log_pow]
              norm_num
            rw [Real.log_pow, hlog_n4]
            have hL_log : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) / 2 := by
              have h1 : (L : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log 2) := by
                have hle := le_trans hL_lt_3d h3d_le
                rw [Real.logb, div_div, mul_comm (Real.log 2) 2] at hle
                exact hle
              have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp h1
              linarith
            have hlogn_6 : 6 * Real.log 2 ≤ Real.log (n : ℝ) :=
              (le_div_iff₀ hlog2_pos).mp hlogn_ge6
            linarith
          have hreal : (2 : ℝ) ^ L ≤ (n : ℝ) / 4 :=
            (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_pow
          simpa using hreal
        exact le_trans (by exact_mod_cast hsum_le_pow) hpow_le
      · have h3h_le_L : 3 * h ≤ L := Nat.not_lt.mp hL3h
        have htail := sum_choose_le_two_mul_choose h h3h_le_L
        have htail_r : ((∑ i ∈ Finset.range (h + 1), L.choose i : ℕ) : ℝ) ≤
            2 * (L.choose h : ℝ) := by
          exact_mod_cast htail
        have hch := choose_le_three_mul_div_pow (L := L) hh_ge1
        have h3Lh : 3 * (L : ℝ) / (h : ℝ) ≤ B / 4 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hh_ge1)]
          nlinarith
        have hpow_le : (3 * (L : ℝ) / (h : ℝ)) ^ h ≤ (B / 4) ^ h :=
          pow_le_pow_left₀ (by positivity) h3Lh h
        have hB4_pow : 2 * (B / 4) ^ h ≤ (1 / 2 : ℝ) * B ^ h := by
          rw [div_pow]
          have h4h : (4 : ℝ) ≤ (4 : ℝ) ^ h := by
            calc
              (4 : ℝ) = (4 : ℝ) ^ (1 : ℕ) := (pow_one 4).symm
              _ ≤ (4 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh_ge1
          have h4pos : (0 : ℝ) < (4 : ℝ) ^ h := by positivity
          have hBnn : 0 ≤ B ^ h := by positivity
          rw [mul_div_assoc', div_le_iff₀ h4pos]
          nlinarith
        have hBh_le_n : (1 / 2 : ℝ) * B ^ h ≤ (n : ℝ) / 4 := by
          have hlog_Bh : Real.log (B ^ h) ≤ Real.log ((n : ℝ) / 2) := by
            rw [Real.log_pow, Real.log_div (ne_of_gt hn_real) (by norm_num)]
            have hd_logB : d * Real.log B = Real.log (n : ℝ) / 6 := by
              simp only [d, q, Real.logb]
              have hlogB_ne : Real.log B ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
              have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
              field_simp
            have hh_logB : (h : ℝ) * Real.log B ≤ Real.log (n : ℝ) / 6 := by
              rw [← hd_logB]
              exact mul_le_mul_of_nonneg_right hh_le_d (Real.log_nonneg (by linarith))
            have hlogn_6 : 6 * Real.log 2 ≤ Real.log (n : ℝ) :=
              (le_div_iff₀ hlog2_pos).mp hlogn_ge6
            linarith
          have hreal : B ^ h ≤ (n : ℝ) / 2 :=
            (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_Bh
          linarith
        linarith
    -- Split early flow at time L into short (≤ h hops) and long (> h hops) paths.
    have hearly : ∑ u : Fin n, ∑ v : Fin n,
        min (B / (n : ℝ))
          (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) ≤
        (1 / 2 : ℝ) * ((n : ℝ) * B) := by
      have hsplit_uv : ∀ u v : Fin n,
          min (B / (n : ℝ))
            (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) ≤
          min (B / (n : ℝ))
            (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
              P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P) +
          ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
            P.completionTime ≤ L ∧ h < P.physEdgeCount, f P := by
        intro u v
        set F_short := ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
          P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P
        set F_long := ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
          P.completionTime ≤ L ∧ h < P.physEdgeCount, f P
        have heq :
            (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P) =
            F_short + F_long := by
          have := (Finset.sum_filter_add_sum_filter_not
            (Finset.univ.filter fun P : TimePath n T ↦
              P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L)
            (fun P : TimePath n T ↦ P.physEdgeCount ≤ h) f).symm
          rw [this]
          congr 1 <;> apply Finset.sum_congr _ fun _ _ ↦ rfl <;> ext P <;>
            simp [and_assoc]
        rw [heq]
        have hFlong_nn : 0 ≤ F_long := Finset.sum_nonneg fun P _ ↦ hf.nonneg P
        rcases min_choice (B / (n : ℝ)) F_short with hm | hm
        · rw [hm]
          linarith [min_le_left (B / (n : ℝ)) (F_short + F_long)]
        · rw [hm]
          linarith [min_le_right (B / (n : ℝ)) (F_short + F_long)]
      have hshort_sum :
          ∑ u : Fin n, ∑ v : Fin n,
            min (B / (n : ℝ))
              (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P) ≤
          (1 / 4 : ℝ) * ((n : ℝ) * B) := by
        have hu : ∀ u : Fin n,
            ∑ v : Fin n,
              min (B / (n : ℝ))
                (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                  P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P) ≤
            (1 / 4 : ℝ) * B := by
          intro u
          let R := Finset.univ.filter fun v : Fin n ↦
            ∃ P : TimePath n T, 0 < f P ∧ P.src = u ∧ P.dst = v ∧
              P.completionTime ≤ L ∧ P.physEdgeCount ≤ h
          have hsub :
              ∑ v : Fin n,
                min (B / (n : ℝ))
                  (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                    P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P) =
              ∑ v ∈ R,
                min (B / (n : ℝ))
                  (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                    P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro v _ hvnot
            have h0 : ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P = 0 := by
              apply Finset.sum_eq_zero; intro P hP
              rw [Finset.mem_filter] at hP
              by_contra hnz
              apply hvnot
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, P, lt_of_le_of_ne (hf.nonneg P) (Ne.symm hnz),
                hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2⟩
            rw [h0, min_eq_right (le_of_lt (div_pos hB_pos hn_real))]
          rw [hsub]
          calc
            ∑ v ∈ R, _ ≤ ∑ _v ∈ R, (B / (n : ℝ)) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
            _ = (R.card : ℝ) * (B / (n : ℝ)) := by simp
            _ ≤ ((n : ℝ) / 4) * (B / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (hshort_card u) (le_of_lt (div_pos hB_pos hn_real))
            _ = (1 / 4 : ℝ) * B := by field_simp
        calc
          _ ≤ ∑ _u : Fin n, (1 / 4 : ℝ) * B := Finset.sum_le_sum fun u _ ↦ hu u
          _ = (1 / 4 : ℝ) * ((n : ℝ) * B) := by simp; ring
      have hlong_sum :
          ∑ u : Fin n, ∑ v : Fin n,
            ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
              P.completionTime ≤ L ∧ h < P.physEdgeCount, f P ≤
          (1 / 4 : ℝ) * ((n : ℝ) * B) := by
        have hcollapse :
            ∑ u : Fin n, ∑ v : Fin n,
              ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                P.completionTime ≤ L ∧ h < P.physEdgeCount, f P =
            ∑ P : TimePath n T with P.completionTime ≤ L ∧ h < P.physEdgeCount, f P := by
          have := sum_pairFlow_eq_sum (fun P : TimePath n T ↦
            if P.completionTime ≤ L ∧ h < P.physEdgeCount then f P else 0)
          simp only [pairFlow_eq_sum, Finset.sum_filter] at this ⊢
          convert this using 2 with u
          apply Finset.sum_congr rfl; intro v _
          apply Finset.sum_congr rfl; intro P _
          by_cases h1 : P.src = u ∧ P.dst = v <;>
            by_cases h2 : P.completionTime ≤ L ∧ h < P.physEdgeCount <;>
            simp [h1, h2]
        rw [hcollapse]
        -- Each long path with completionTime ≤ L contributes ≥ d to physical edges in steps < L.
        have hd_mul :
            d * ∑ P : TimePath n T with P.completionTime ≤ L ∧ h < P.physEdgeCount, f P ≤
            (n : ℝ) * (L : ℝ) := by
          rw [Finset.mul_sum]
          have h1 :
              ∑ P : TimePath n T with P.completionTime ≤ L ∧ h < P.physEdgeCount, d * f P ≤
              ∑ P : TimePath n T with P.completionTime ≤ L, (P.physEdgeCount : ℝ) * f P := by
            calc
              _ ≤ ∑ P : TimePath n T with P.completionTime ≤ L ∧ h < P.physEdgeCount,
                    (P.physEdgeCount : ℝ) * f P := by
                  apply Finset.sum_le_sum; intro P hP
                  rw [Finset.mem_filter] at hP
                  have hge : d ≤ (P.physEdgeCount : ℝ) := by
                    have hsucc : (h : ℝ) + 1 ≤ (P.physEdgeCount : ℝ) := by
                      exact_mod_cast hP.2.2
                    linarith
                  exact mul_le_mul_of_nonneg_right hge (hf.nonneg P)
              _ ≤ ∑ P : TimePath n T with P.completionTime ≤ L, (P.physEdgeCount : ℝ) * f P := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro P hP
                    rw [Finset.mem_filter] at hP ⊢
                    exact ⟨Finset.mem_univ _, hP.2.1⟩
                  · intro P _ _; exact mul_nonneg (Nat.cast_nonneg _) (hf.nonneg P)
          have h2 :
              ∑ P : TimePath n T with P.completionTime ≤ L, (P.physEdgeCount : ℝ) * f P ≤
              ∑ s : Fin T with s.val < L, ∑ a : Fin n, outPhysFlow f s a := by
            let fL : TimePath n T → ℝ := fun P ↦ if P.completionTime ≤ L then f P else 0
            have hdc := sum_physEdgeFlow_eq_sum_physEdgeCount fL
            have hlhs_eq :
                ∑ P : TimePath n T with P.completionTime ≤ L, (P.physEdgeCount : ℝ) * f P =
                ∑ P : TimePath n T, (P.physEdgeCount : ℝ) * fL P := by
              rw [Finset.sum_filter]
              apply Finset.sum_congr rfl; intro P _
              simp only [fL]
              split_ifs <;> ring
            rw [hlhs_eq, ← hdc]
            have hzero_s : ∀ s : Fin T, ¬ s.val < L →
                ∑ a : Fin n, ∑ b : Fin n, physEdgeFlow fL s a b = 0 := by
              intro s hs
              apply Finset.sum_eq_zero; intro a _
              apply Finset.sum_eq_zero; intro b _
              apply Finset.sum_eq_zero; intro P hP
              rw [Finset.mem_filter] at hP
              have hnot : ¬ P.completionTime ≤ L := fun hPL ↦ hs (lt_of_lt_of_le hP.2.2.1 hPL)
              simp only [fL, hnot, ↓reduceIte]
            have hsub_s :
                ∑ s : Fin T, ∑ a : Fin n, ∑ b : Fin n, physEdgeFlow fL s a b =
                ∑ s : Fin T with s.val < L, ∑ a : Fin n, ∑ b : Fin n, physEdgeFlow fL s a b := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro s _ hs
              rw [Finset.mem_filter] at hs
              exact hzero_s s (fun hlt ↦ hs ⟨Finset.mem_univ _, hlt⟩)
            rw [hsub_s]
            apply Finset.sum_le_sum; intro s _
            apply Finset.sum_le_sum; intro a _
            rw [outPhysFlow_eq_sum]
            apply Finset.sum_le_sum; intro b _
            apply Finset.sum_le_sum; intro P _
            simp only [fL]
            split_ifs
            · exact le_rfl
            · exact hf.nonneg P
          have h3 : ∑ s : Fin T with s.val < L, ∑ a : Fin n, outPhysFlow f s a ≤
              (n : ℝ) * (L : ℝ) := by
            have hcard_s : (Finset.univ.filter fun s : Fin T ↦ s.val < L).card ≤ L := by
              have hsub : (Finset.univ.filter fun s : Fin T ↦ s.val < L).image Fin.val ⊆
                  Finset.range L := by
                intro k hk
                rw [Finset.mem_image] at hk
                rcases hk with ⟨s, hs, rfl⟩
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
              calc
                (Finset.univ.filter fun s : Fin T ↦ s.val < L).card
                  = ((Finset.univ.filter fun s : Fin T ↦ s.val < L).image Fin.val).card :=
                    (Finset.card_image_of_injective _ Fin.val_injective).symm
                _ ≤ (Finset.range L).card := Finset.card_le_card hsub
                _ = L := Finset.card_range L
            calc
              ∑ s : Fin T with s.val < L, ∑ a : Fin n, outPhysFlow f s a
                ≤ ∑ _s : Fin T with _s.val < L, ∑ _a : Fin n, (1 : ℝ) :=
                  Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ hf.out_cap s a
              _ = ((Finset.univ.filter fun s : Fin T ↦ s.val < L).card : ℝ) * (n : ℝ) := by
                  simp [mul_comm]
              _ ≤ (L : ℝ) * (n : ℝ) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_s) (Nat.cast_nonneg n)
              _ = (n : ℝ) * (L : ℝ) := mul_comm _ _
          linarith
        have hstep_div :
            ∑ P : TimePath n T with P.completionTime ≤ L ∧ h < P.physEdgeCount, f P ≤
              (n : ℝ) * (L : ℝ) / d :=
          (le_div_iff₀ hd_pos).mpr (by linarith)
        have hbound_nL : (n : ℝ) * (L : ℝ) / d ≤ (1 / 4 : ℝ) * ((n : ℝ) * B) := by
          rw [div_le_iff₀ hd_pos]
          nlinarith
        linarith
      calc
        ∑ u : Fin n, ∑ v : Fin n,
            min (B / (n : ℝ))
              (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧ P.completionTime ≤ L, f P)
          ≤ ∑ u : Fin n, ∑ v : Fin n,
              (min (B / (n : ℝ))
                (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                  P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P) +
              ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                P.completionTime ≤ L ∧ h < P.physEdgeCount, f P) :=
            Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hsplit_uv u v
        _ = (∑ u : Fin n, ∑ v : Fin n,
              min (B / (n : ℝ))
                (∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                  P.completionTime ≤ L ∧ P.physEdgeCount ≤ h, f P)) +
            (∑ u : Fin n, ∑ v : Fin n,
              ∑ P : TimePath n T with P.src = u ∧ P.dst = v ∧
                P.completionTime ≤ L ∧ h < P.physEdgeCount, f P) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ (1 / 2 : ℝ) * ((n : ℝ) * B) := by linarith
    have hcut := lower_of_early_flow_bound hn_pos hB_pos hf L hearly
    have hBd : B * Real.logb 2 (n : ℝ) / Real.logb 2 B = 6 * (B * d) := by
      simp only [d, q]
      ring
    rw [hBd]
    constructor <;> linarith

end Papers.arxiv_2511_12854
