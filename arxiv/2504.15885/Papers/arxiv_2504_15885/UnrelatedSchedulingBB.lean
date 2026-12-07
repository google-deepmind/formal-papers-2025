module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koppány István Encz, Monaldo Mastrolilli,
   Eleonora Vercesi, "Branch-and-Bound Algorithms as Polynomial-time Approximation Schemes",
   arXiv:2504.15885 (v3), https://arxiv.org/abs/2504.15885. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Papers.arxiv_2504_15885.UnrelatedSchedulingLP
public import Papers.arxiv_2504_15885.UnrelatedSchedulingState

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Node-Count Complexity Bounds for Branch-and-Bound Unrelated Machine Scheduling

Formalization in Lean with standard axioms of the $m^{\lfloor m^2 / \varepsilon \rfloor}$
processed-node bounds for $A^{\mathrm{unrel}}_\varepsilon$ (best-first selection) and
$A^{\mathrm{BFS\text{-}unrel}}_\varepsilon$ (breadth-first selection) from Encz, Mastrolilli,
and Vercesi (`arXiv:2504.15885v3`, Section 3.2 and Section 7).

## Main declarations

- **Best-first node-count bound**: `unrelBB_processedNodes_le`.
- **Breadth-first node-count bound**: `unrelBFSBB_processedNodes_le`.
- **Benchmark witness**: `benchmarkNatP` and `benchmark_unrelBB_witness`, instantiating `unrelBB`
  and `unrelBFSBB` on a non-degenerate 3-job, 2-machine instance.

## Source correspondence

- Best-first EPTAS processed-node bound $m^{\lfloor m^2 / \varepsilon \rfloor}$:
  `unrelBB_processedNodes_le`.
- Breadth-first EPTAS processed-node bound $m^{\lfloor m^2 / \varepsilon \rfloor}$:
  `unrelBFSBB_processedNodes_le`.

## Formalization Notes

None in Section 3.2 or Section 7.
-/

@[expose] public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Best-First Node-Count Bound -/

private noncomputable def jobPrec {n : ℕ} (f : Fin n → ℝ) (j₁ j₂ : Fin n) : Prop :=
  f j₂ < f j₁ ∨ (f j₁ = f j₂ ∧ j₁.1 < j₂.1)

private lemma jobPrec_irrefl {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : ¬ jobPrec f j j := by
  rintro (hlt | ⟨_, hlt⟩) <;> exact lt_irrefl _ hlt

private lemma jobPrec_trans {n : ℕ} (f : Fin n → ℝ) {j₁ j₂ j₃ : Fin n}
    (h12 : jobPrec f j₁ j₂) (h23 : jobPrec f j₂ j₃) : jobPrec f j₁ j₃ := by
  rcases h12 with hlt12 | ⟨heq12, hidx12⟩ <;> rcases h23 with hlt23 | ⟨heq23, hidx23⟩
  · exact Or.inl (lt_trans hlt23 hlt12)
  · exact Or.inl (heq23 ▸ hlt12)
  · exact Or.inl (heq12.symm ▸ hlt23)
  · exact Or.inr ⟨heq12.trans heq23, lt_trans hidx12 hidx23⟩

private lemma jobPrec_trichotomous {n : ℕ} (f : Fin n → ℝ) (j₁ j₂ : Fin n) :
    jobPrec f j₁ j₂ ∨ j₁ = j₂ ∨ jobPrec f j₂ j₁ := by
  rcases lt_trichotomy (f j₂) (f j₁) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy j₁.1 j₂.1 with h1 | h2 | h3
    · exact Or.inl (Or.inr ⟨heq.symm, h1⟩)
    · exact Or.inr (Or.inl (Fin.ext h2))
    · exact Or.inr (Or.inr (Or.inr ⟨heq, h3⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private noncomputable def jobRank {n : ℕ} (f : Fin n → ℝ) (j : Fin n) : ℕ :=
  @Finset.card (Fin n)
    (@Finset.filter (Fin n) (fun j' => jobPrec f j' j) (Classical.decPred _) Finset.univ)

private lemma jobRank_injective {n : ℕ} (f : Fin n → ℝ) : Function.Injective (jobRank f) := by
  classical
  intro j₁ j₂ heq
  rcases jobPrec_trichotomous f j₁ j₂ with h12 | rfl | h21
  · have hsub : Finset.univ.filter (fun j' => jobPrec f j' j₁) ⊂
        Finset.univ.filter (fun j' => jobPrec f j' j₂) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨j₁, ?_, ?_⟩
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        exact jobPrec_trans f hj' h12
      · simp [h12]
      · simp [jobPrec_irrefl]
    have hlt := Finset.card_lt_card hsub
    change jobRank f j₁ < jobRank f j₂ at hlt
    omega
  · rfl
  · have hsub : Finset.univ.filter (fun j' => jobPrec f j' j₂) ⊂
        Finset.univ.filter (fun j' => jobPrec f j' j₁) := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨j₂, ?_, ?_⟩
      · intro j' hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
        exact jobPrec_trans f hj' h21
      · simp [h21]
      · simp [jobPrec_irrefl]
    have hlt := Finset.card_lt_card hsub
    change jobRank f j₂ < jobRank f j₁ at hlt
    omega

private noncomputable def topJobs {n : ℕ} (f : Fin n → ℝ) (D : ℕ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j => jobRank f j < D) (Classical.decPred _) Finset.univ

private lemma card_topJobs_le {n : ℕ} (f : Fin n → ℝ) (D : ℕ) :
    (topJobs f D).card ≤ D := by
  classical
  have hinj : Set.InjOn (jobRank f) (topJobs f D) := (jobRank_injective f).injOn
  have himg : Set.MapsTo (jobRank f) (topJobs f D) (Finset.range D) := by
    intro j hj
    have hj' : jobRank f j < D := by simpa [topJobs] using hj
    exact Finset.mem_range.mpr hj'
  simpa using Finset.card_le_card_of_injOn (jobRank f) himg hinj

private lemma pivot_mem_topJobs {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) (l : List (Fin n × Fin m)) (hnodup : (l.map Prod.fst).Nodup)
    {jStar : Fin n} (hbr : (mkBBNode P l).branchJob? = some jStar)
    (hgap : (1 + ε) * ((mkBBNode P l).lb : ℝ) < ((mkBBNode P l).ub : ℝ)) :
    jStar ∈ topJobs (minProcTime (castProc P)) (Nat.floor ((m : ℝ) ^ 2 / ε)) := by
  classical
  let v := mkBBNode P l
  have hub_le := mkBBNode_ub_le P l hnodup
  rw [hbr] at hub_le
  have hv_lb_nn : (0 : ℝ) ≤ (v.lb : ℝ) := Nat.cast_nonneg _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have heps_lb : ε * (v.lb : ℝ) < (m : ℝ) * minProcTime (castProc P) jStar := by
    change (1 + ε) * (v.lb : ℝ) < (v.ub : ℝ) at hgap
    change (v.ub : ℝ) ≤ (v.lb : ℝ) + (m : ℝ) * minProcTime (castProc P) jStar at hub_le
    linarith
  have hjStar_pos : 0 < minProcTime (castProc P) jStar := by
    have hnn : 0 ≤ ε * (v.lb : ℝ) := mul_nonneg hε.le hv_lb_nn
    nlinarith
  have hsum_lb : ∑ j : Fin n, minProcTime (castProc P) j ≤ (m : ℝ) * (v.lb : ℝ) :=
    sum_minProcTime_le_mul_lb P l hnodup
  have heps_sum : ε * (∑ j : Fin n, minProcTime (castProc P) j) <
      (m : ℝ) ^ 2 * minProcTime (castProc P) jStar := by
    calc
      ε * (∑ j : Fin n, minProcTime (castProc P) j)
          ≤ ε * ((m : ℝ) * (v.lb : ℝ)) := mul_le_mul_of_nonneg_left hsum_lb hε.le
      _ = (m : ℝ) * (ε * (v.lb : ℝ)) := by ring
      _ < (m : ℝ) * ((m : ℝ) * minProcTime (castProc P) jStar) :=
            mul_lt_mul_of_pos_left heps_lb hm_pos
      _ = (m : ℝ) ^ 2 * minProcTime (castProc P) jStar := by ring
  let f := minProcTime (castProc P)
  let S : Finset (Fin n) := Finset.univ.filter (fun j' => jobPrec f j' jStar)
  have hjStar_not_S : jStar ∉ S := by
    simp [S, jobPrec_irrefl]
  have hge_on_insert : ∀ j' ∈ insert jStar S, f jStar ≤ f j' := by
    intro j' hj'
    rcases Finset.mem_insert.mp hj' with rfl | hj'_S
    · exact le_rfl
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj'_S
      rcases hj'_S with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq.symm
  have hS_le_sum : ((jobRank f jStar + 1 : ℕ) : ℝ) * f jStar ≤ ∑ j : Fin n, f j := by
    have hcard : (insert jStar S).card = jobRank f jStar + 1 := by
      rw [Finset.card_insert_of_notMem hjStar_not_S]
      rfl
    calc
      ((jobRank f jStar + 1 : ℕ) : ℝ) * f jStar
          = ((insert jStar S).card : ℝ) * f jStar := by rw [hcard]
      _ = ∑ _j' ∈ insert jStar S, f jStar := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j' ∈ insert jStar S, f j' := Finset.sum_le_sum hge_on_insert
      _ ≤ ∑ j' : Fin n, f j' :=
            Finset.sum_le_univ_sum_of_nonneg fun j' =>
              minProcTime_nonneg (fun a b => Nat.cast_nonneg _) j'
  have hrank_lt : ((jobRank f jStar + 1 : ℕ) : ℝ) < (m : ℝ) ^ 2 / ε := by
    rw [lt_div_iff₀ hε]
    have hmul1 : ((jobRank f jStar + 1 : ℕ) : ℝ) * ε * f jStar ≤
        ε * (∑ j : Fin n, f j) := by
      have hcomm : ((jobRank f jStar + 1 : ℕ) : ℝ) * ε * f jStar =
          ε * (((jobRank f jStar + 1 : ℕ) : ℝ) * f jStar) := by ring
      rw [hcomm]
      exact mul_le_mul_of_nonneg_left hS_le_sum hε.le
    have hmul2 : ((jobRank f jStar + 1 : ℕ) : ℝ) * ε * f jStar < (m : ℝ) ^ 2 * f jStar :=
      lt_of_le_of_lt hmul1 heps_sum
    exact lt_of_mul_lt_mul_right hmul2 hjStar_pos.le
  have hD_lt : (m : ℝ) ^ 2 / ε < (Nat.floor ((m : ℝ) ^ 2 / ε) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hnat_lt : jobRank f jStar + 1 < Nat.floor ((m : ℝ) ^ 2 / ε) + 1 := by
    push_cast at hrank_lt
    have hreal_lt : ((jobRank f jStar + 1 : ℕ) : ℝ) <
        ((Nat.floor ((m : ℝ) ^ 2 / ε) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hreal_lt
  have hlt_floor : jobRank f jStar < Nat.floor ((m : ℝ) ^ 2 / ε) :=
    Nat.lt_of_succ_lt_succ hnat_lt
  simp only [topJobs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hlt_floor

private lemma root_ub_le_mul_lb {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) :
    ((mkBBNode P []).ub : ℝ) ≤ ((m : ℝ) + 1) * ((mkBBNode P []).lb : ℝ) := by
  have hnodup : (([] : List (Fin n × Fin m)).map Prod.fst).Nodup := List.nodup_nil
  have hub_le := mkBBNode_ub_le P [] hnodup
  have hlb_nn : (0 : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  cases hbr : (mkBBNode P []).branchJob? with
  | none =>
    rw [hbr] at hub_le
    nlinarith
  | some jStar =>
    rw [hbr] at hub_le
    simp only [mkBBNode_branchJob?, mkBBNode_vertex] at hbr
    obtain ⟨hjStar_mem, _⟩ := maxMinProcFracJob?_eq_some P _ hbr
    obtain ⟨i, hi_pos, _⟩ := mem_fracJobs.mp hjStar_mem
    let emptyList : List (Fin n × Fin m) := []
    have hvtx := extremePoints_subset
      (subproblemVertex_mem_extremePoints P (fixedJobSet emptyList) (pathOverhead P emptyList))
    have hp_le : minProcTime (castProc P) jStar ≤ ((mkBBNode P []).lb : ℝ) := by
      have hnot_gt : ¬ (castProc (subProcTime P (fixedJobSet emptyList)) jStar i >
          ((mkBBNode P []).lb : ℝ)) := by
        intro hgt
        have hx0 := hvtx.2.1 jStar i hgt
        linarith
      have hle_i : (P jStar i : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := by
        simpa [emptyList, fixedJobSet_def, subProcTime_def] using not_lt.mp hnot_gt
      exact le_trans (minProcTime_le (castProc P) jStar i) hle_i
    nlinarith

private lemma single_machine_root_ub_le_lb {n : ℕ} (P : Fin n → Fin 1 → ℕ) :
    ((mkBBNode P []).ub : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := by
  have hnodup : (([] : List (Fin n × Fin 1)).map Prod.fst).Nodup := List.nodup_nil
  have hub_le := mkBBNode_ub_le P [] hnodup
  cases hbr : (mkBBNode P []).branchJob? with
  | none =>
    rw [hbr] at hub_le
    exact hub_le
  | some jStar =>
    simp only [mkBBNode_branchJob?, mkBBNode_vertex] at hbr
    obtain ⟨hjStar_mem, _⟩ := maxMinProcFracJob?_eq_some P _ hbr
    obtain ⟨i, _, hi_lt⟩ := mem_fracJobs.mp hjStar_mem
    let emptyList : List (Fin n × Fin 1) := []
    have hvtx := extremePoints_subset
      (subproblemVertex_mem_extremePoints P (fixedJobSet emptyList) (pathOverhead P emptyList))
    have hsum := hvtx.2.2.1 jStar
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi0
    simp only [Fin.sum_univ_one] at hsum
    linarith

private lemma vector_toList_eq_of_heq {α : Type*} {k₁ k₂ : ℕ}
    {v₁ : List.Vector α k₁} {v₂ : List.Vector α k₂} (hk : k₁ = k₂) (hv : v₁ ≍ v₂) :
    v₁.toList = v₂.toList := by
  subst hk
  exact congrArg List.Vector.toList (eq_of_heq hv)

private lemma card_expanded_le_of_depth_lt {n m D : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    (exp : List (BBNode n m)) (hnodup : exp.Nodup)
    (htree : ∀ v ∈ exp, IsTreeNode P v)
    (hdepth : ∀ v ∈ exp, v.fixedList.length < D) :
    exp.length ≤ ∑ d : Fin D, m ^ d.1 := by
  classical
  let f : { v : BBNode n m // v ∈ exp } → Σ d : Fin D, List.Vector (Fin m) d.1 :=
    fun ⟨v, hv⟩ =>
      ⟨⟨v.fixedList.length, hdepth v hv⟩,
       ⟨v.fixedList.map Prod.snd, by simp⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨u, hu⟩ ⟨w, hw⟩ heq
    have hlen : u.fixedList.length = w.fixedList.length :=
      congrArg Fin.val (Sigma.mk.inj_iff.mp heq).1
    have hvec := (Sigma.mk.inj_iff.mp heq).2
    have hmap : u.fixedList.map Prod.snd = w.fixedList.map Prod.snd := by
      have hveq : (⟨u.fixedList.map Prod.snd, by simp⟩ : List.Vector (Fin m) u.fixedList.length) ≍
          (⟨w.fixedList.map Prod.snd, by simp⟩ : List.Vector (Fin m) w.fixedList.length) := hvec
      simpa using vector_toList_eq_of_heq hlen hveq
    exact Subtype.ext (eq_of_isTreeNode_map_snd_eq (htree u hu) (htree w hw) hmap)
  have hcard1 : exp.length = Fintype.card { v : BBNode n m // v ∈ exp } := by
    rw [Fintype.card_of_subtype exp.toFinset (fun _ => List.mem_toFinset),
      List.toFinset_card_of_nodup hnodup]
  have hcard2 : Fintype.card (Σ d : Fin D, List.Vector (Fin m) d.1) = ∑ d : Fin D, m ^ d.1 := by
    simp [Fintype.card_sigma]
  rw [hcard1, ← hcard2]
  exact Fintype.card_le_of_injective f hinj

private lemma one_add_sum_pow_le {m D : ℕ} (hm : 2 ≤ m) (hD : 1 ≤ D) :
    1 + (∑ d : Fin D, m ^ d.1) ≤ m ^ D := by
  induction D with
  | zero => omega
  | succ D ih =>
    rcases Nat.eq_zero_or_pos D with rfl | hD_pos
    · simp; omega
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 := ih hD_pos
      have h2 : m ^ D + m ^ D ≤ m ^ (D + 1) := by
        calc
          m ^ D + m ^ D = 2 * m ^ D := by ring
          _ ≤ m * m ^ D := Nat.mul_le_mul_right _ hm
          _ = m ^ (D + 1) := by rw [pow_succ, mul_comm]
      omega

private lemma runBBLoop_stop_at_root (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) {ε : ℝ}
    (hroot : ((mkBBNode P []).ub : ℝ) ≤ (1 + ε) * ((mkBBNode P []).lb : ℝ)) :
    runBBLoop strategy P ε (initBBState P) = initBBState P :=
  runBBLoop_stop_of_done strategy P ε (Or.inr hroot)

private noncomputable def iterState (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (k : ℕ) : BBState n m :=
  (bbStep strategy P)^[k] (initBBState P)

private lemma iterState_inv (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (k : ℕ) :
    BBInv P (iterState strategy P k) := by
  induction k with
  | zero => exact initBBState_inv P
  | succ k ih =>
    rw [iterState, Function.iterate_succ_apply']
    cases hq : (iterState strategy P k).queue with
    | nil =>
      have hpop : popNode strategy (iterState strategy P k).queue = none := by
        rw [hq]
        cases strategy <;> rfl
      change BBInv P (bbStep strategy P (iterState strategy P k))
      rw [bbStep_def, hpop]
      exact ih
    | cons hd tl =>
      exact bbStep_preserves_inv strategy P ih
        (fun h => by change (iterState strategy P k).queue = [] at h; rw [hq] at h; contradiction)

private lemma exists_iter_eq_runBBLoop (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (ε : ℝ) :
    ∃ K : ℕ,
      runBBLoop strategy P ε (initBBState P) = iterState strategy P K ∧
      (∀ k < K, (iterState strategy P k).queue ≠ [] ∧
        ¬ (((iterState strategy P k).lub : ℝ) ≤
          (1 + ε) * ((iterState strategy P k).llb : ℝ))) := by
  suffices h : ∀ w : ℕ, ∀ k : ℕ,
      queueWeight m n (iterState strategy P k).queue = w →
      ∃ K : ℕ,
        runBBLoop strategy P ε (iterState strategy P k) = iterState strategy P (k + K) ∧
        (∀ j < K, (iterState strategy P (k + j)).queue ≠ [] ∧
          ¬ (((iterState strategy P (k + j)).lub : ℝ) ≤
            (1 + ε) * ((iterState strategy P (k + j)).llb : ℝ))) by
    have h0 := h (queueWeight m n (initBBState P).queue) 0 rfl
    simpa [iterState] using h0
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro k hw
    set s := iterState strategy P k
    have hinv_s := iterState_inv strategy P k
    by_cases hstop : s.queue = [] ∨ (s.lub : ℝ) ≤ (1 + ε) * (s.llb : ℝ)
    · exact ⟨0, by simpa using runBBLoop_stop_of_done strategy P ε hstop,
        fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · obtain ⟨hne, hgap⟩ := not_or.mp hstop
      have hlt := queueWeight_bbStep_lt strategy P s hne hinv_s.queue_tree
      rw [hw] at hlt
      have hnext : bbStep strategy P s = iterState strategy P (k + 1) := by
        simp [s, iterState, Function.iterate_succ_apply']
      obtain ⟨K', hrun, hprev⟩ := ih _ hlt (k + 1) (hnext ▸ rfl)
      refine ⟨K' + 1, ?_, fun j hj => ?_⟩
      · rw [runBBLoop_step_of_continue strategy P ε hinv_s.queue_tree hne hgap, hnext, hrun,
          add_assoc, add_comm 1 K']
      · cases j with
        | zero => exact ⟨hne, hgap⟩
        | succ j =>
          have hj' : j < K' := Nat.succ_lt_succ_iff.mp hj
          rw [show k + (j + 1) = k + 1 + j by omega]
          exact hprev j hj'

private lemma BBInv.listMinLB_le_llb {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {s : BBState n m} (hinv : BBInv P s) (hne : s.queue ≠ []) :
    listMinLB s.queue ≤ s.llb := by
  obtain ⟨u, hu, hlb⟩ := hinv.llb_spec hne
  exact hlb ▸ listMinLB_le hu

private lemma bestFirst_expanded_depth_lt {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ v ∈ (runBBLoop .bestFirst P ε (initBBState P)).expanded,
      v.fixedList.length < Nat.floor ((m : ℝ) ^ 2 / ε) := by
  set D := Nat.floor ((m : ℝ) ^ 2 / ε)
  obtain ⟨K, hrun_eq, hprev⟩ := exists_iter_eq_runBBLoop .bestFirst P ε
  rw [hrun_eq]
  let top := topJobs (minProcTime (castProc P)) D
  have hpivot : ∀ t < K, ∃ wt rest_t jS,
      popNode .bestFirst (iterState .bestFirst P t).queue = some (wt, rest_t) ∧
      (iterState .bestFirst P t).queue.Perm (wt :: rest_t) ∧
      IsTreeNode P wt ∧ wt.branchJob? = some jS ∧ jS ∈ top ∧ jS ∉ wt.fixedJobs := by
    intro t ht_lt
    obtain ⟨hne_t, hgap_t⟩ := hprev t ht_lt
    have hinv_t := iterState_inv .bestFirst P t
    obtain ⟨wt, rest_t, hpop_t, hperm_t, hlb_t⟩ := popNode_spec .bestFirst hne_t
    have hwt_mem : wt ∈ (iterState .bestFirst P t).queue :=
      hperm_t.symm.subset List.mem_cons_self
    have hwt_tree := hinv_t.queue_tree wt hwt_mem
    have hwt_gap : (1 + ε) * ((mkBBNode P wt.fixedList).lb : ℝ) <
        ((mkBBNode P wt.fixedList).ub : ℝ) := by
      rw [← hwt_tree.eq_mkBBNode]
      have h1 : (1 + ε) * ((iterState .bestFirst P t).llb : ℝ) <
          ((iterState .bestFirst P t).lub : ℝ) := not_le.mp hgap_t
      have h2 : ((iterState .bestFirst P t).lub : ℝ) ≤ (wt.ub : ℝ) :=
        Nat.cast_le.mpr (hinv_t.lub_le_ub wt hwt_mem)
      have h3 : (wt.lb : ℝ) ≤ ((iterState .bestFirst P t).llb : ℝ) := by
        rw [hlb_t rfl]
        exact Nat.cast_le.mpr (hinv_t.listMinLB_le_llb hne_t)
      have h1eps : 0 < 1 + ε := by linarith
      nlinarith
    have hwt_br : ∃ jS, wt.branchJob? = some jS := by
      cases hbr : wt.branchJob? with
      | none =>
        have hub_le := mkBBNode_ub_le P wt.fixedList hwt_tree.nodup
        rw [← hwt_tree.eq_mkBBNode, hbr] at hub_le
        have hlt : (wt.lb : ℝ) < (wt.ub : ℝ) := by
          have h1 : (1 + ε) * ((mkBBNode P wt.fixedList).lb : ℝ) <
              ((mkBBNode P wt.fixedList).ub : ℝ) := hwt_gap
          rw [← hwt_tree.eq_mkBBNode] at h1
          have hlb_nn : (0 : ℝ) ≤ (wt.lb : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith
      | some jS => exact ⟨jS, rfl⟩
    obtain ⟨jS, hjS_br⟩ := hwt_br
    have hjS_top : jS ∈ top := pivot_mem_topJobs P hε wt.fixedList hwt_tree.nodup
      (by rw [← hwt_tree.eq_mkBBNode]; exact hjS_br) hwt_gap
    have hjS_unfixed : jS ∉ wt.fixedJobs :=
      not_mem_fixedJobs_of_branchJob? hwt_tree hjS_br
    exact ⟨wt, rest_t, jS, hpop_t, hperm_t, hwt_tree, hjS_br, hjS_top, hjS_unfixed⟩
  have htop_inv : ∀ t ≤ K,
      ∀ u ∈ (iterState .bestFirst P t).queue ++ (iterState .bestFirst P t).expanded,
        u.fixedJobs ⊆ top := by
    intro t ht
    induction t with
    | zero =>
      intro u hu
      simp only [iterState, Function.iterate_zero_apply, initBBState_def, List.append_nil,
        List.mem_singleton] at hu
      subst hu
      simp [fixedJobSet_def]
    | succ t iht =>
      have iht' := iht (Nat.le_of_succ_le ht)
      obtain ⟨wt, rest_t, jS, hpop_t, hperm_t, hwt_tree, hjS_br, hjS_top, _⟩ :=
        hpivot t (Nat.lt_of_succ_le ht)
      have hwt_mem : wt ∈ (iterState .bestFirst P t).queue :=
        hperm_t.symm.subset List.mem_cons_self
      have hwt_top := iht' wt (List.mem_append_left _ hwt_mem)
      intro u hu
      rw [iterState, Function.iterate_succ_apply'] at hu
      change u ∈ (bbStep .bestFirst P (iterState .bestFirst P t)).queue ++
        (bbStep .bestFirst P (iterState .bestFirst P t)).expanded at hu
      simp only [bbStep_def, hpop_t, List.mem_append, List.mem_filter, List.mem_cons] at hu
      rcases hu with (hu_r | ⟨hu_c, _⟩) | (rfl | hu_e)
      · exact iht' u (List.mem_append_left _
          (hperm_t.symm.subset (List.mem_cons_of_mem _ hu_r)))
      · simp only [expandChildren_def, hjS_br, List.mem_map] at hu_c
        obtain ⟨i, _, rfl⟩ := hu_c
        have hwt_fj : wt.fixedJobs = fixedJobSet wt.fixedList := by
          cases hwt_tree <;> rfl
        have hfj : (mkBBNode P ((jS, i) :: wt.fixedList)).fixedJobs =
            insert jS wt.fixedJobs := by
          simp [hwt_fj, fixedJobSet_def]
        rw [hfj]
        exact Finset.insert_subset_iff.mpr ⟨hjS_top, hwt_top⟩
      · exact hwt_top
      · exact iht' u (List.mem_append_right _ hu_e)
  have hexp_inv : ∀ t ≤ K, ∀ v ∈ (iterState .bestFirst P t).expanded,
      v.fixedList.length < D := by
    intro t ht
    induction t with
    | zero => intro v hv; simp [iterState, initBBState_def] at hv
    | succ t iht =>
      have iht' := iht (Nat.le_of_succ_le ht)
      obtain ⟨wt, rest_t, jS, hpop_t, hperm_t, hwt_tree, _, hjS_top, hjS_unfixed⟩ :=
        hpivot t (Nat.lt_of_succ_le ht)
      have hwt_mem : wt ∈ (iterState .bestFirst P t).queue :=
        hperm_t.symm.subset List.mem_cons_self
      have hwt_top := htop_inv t (Nat.le_of_succ_le ht) wt (List.mem_append_left _ hwt_mem)
      have hwt_depth : wt.fixedList.length < D := by
        have hwt_fj : wt.fixedJobs = fixedJobSet wt.fixedList := by
          cases hwt_tree <;> rfl
        have hcard : wt.fixedList.length = wt.fixedJobs.card := by
          rw [hwt_fj, fixedJobSet_def, List.toFinset_card_of_nodup hwt_tree.nodup, List.length_map]
        have hle1 : (insert jS wt.fixedJobs).card ≤ top.card :=
          Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hjS_top, hwt_top⟩)
        rw [Finset.card_insert_of_notMem hjS_unfixed] at hle1
        have hle2 : top.card ≤ D := card_topJobs_le (minProcTime (castProc P)) D
        omega
      intro v hv
      rw [iterState, Function.iterate_succ_apply'] at hv
      change v ∈ (bbStep .bestFirst P (iterState .bestFirst P t)).expanded at hv
      simp only [bbStep_def, hpop_t, List.mem_cons] at hv
      rcases hv with rfl | hv_e
      · exact hwt_depth
      · exact iht' v hv_e
  exact hexp_inv K le_rfl

/-- Processed-node bound for $A^{\mathrm{unrel}}_\varepsilon$ (best-first selection): for every
`ε > 0`, `unrelBB P ε` processes at most `m ^ Nat.floor (m^2 / ε)` nodes. -/
theorem unrelBB_processedNodes_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (unrelBB P ε).processedNodes ≤ m ^ Nat.floor ((m : ℝ) ^ 2 / ε) := by
  set D := Nat.floor ((m : ℝ) ^ 2 / ε)
  by_cases hD0 : D = 0
  · have hlt1 : (m : ℝ) ^ 2 / ε < 1 := by
      by_contra! hge
      have hle : 1 ≤ D := Nat.le_floor (by exact_mod_cast hge)
      omega
    have hm2_lt : (m : ℝ) ^ 2 < ε := (div_lt_one hε).mp hlt1
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
      nlinarith
    have hroot : ((mkBBNode P []).ub : ℝ) ≤ (1 + ε) * ((mkBBNode P []).lb : ℝ) := by
      have h1 := root_ub_le_mul_lb P
      have hlb_nn : (0 : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [unrelBB_processedNodes P ε, runBBLoop_stop_at_root .bestFirst P hroot]
    simp [initBBState_def, hD0]
  · have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · exact absurd (NeZero.pos m) (by omega)
    · have hroot : ((mkBBNode P []).ub : ℝ) ≤ (1 + ε) * ((mkBBNode P []).lb : ℝ) := by
        have h1 := single_machine_root_ub_le_lb P
        have hlb_nn : (0 : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [unrelBB_processedNodes P ε, runBBLoop_stop_at_root .bestFirst P hroot]
      simp [initBBState_def]
    · have hm_ge2 : 2 ≤ m := hm2
      set final := runBBLoop .bestFirst P ε (initBBState P)
      obtain ⟨hinv_f, _⟩ := runBBLoop_inv .bestFirst P ε (initBBState P) (initBBState_inv P)
      have hdepth_f : ∀ v ∈ final.expanded, v.fixedList.length < D :=
        bestFirst_expanded_depth_lt P hε
      have hlen_f := card_expanded_le_of_depth_lt P final.expanded hinv_f.expanded_nodup
        hinv_f.expanded_tree hdepth_f
      rw [unrelBB_processedNodes P ε]
      change final.processedNodes ≤ m ^ D
      rw [hinv_f.processed_eq]
      exact le_trans (Nat.add_le_add_left hlen_f 1) (one_add_sum_pow_le hm_ge2 hD_pos)

/-! ### Breadth-First Node-Count Bound -/

private lemma stay_in_queue_of_not_popped (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) {K : ℕ}
    (hprev : ∀ k < K, (iterState strategy P k).queue ≠ [])
    {t₀ : ℕ} (ht₀ : t₀ ≤ K) {x : BBNode n m} (hx : x ∈ (iterState strategy P t₀).queue)
    (hno : ∀ t < K, ∀ rest', popNode strategy (iterState strategy P t).queue ≠ some (x, rest')) :
    x ∈ (iterState strategy P K).queue := by
  induction ht₀ with
  | refl => exact hx
  | @step m' hm' ih =>
    have hx_m' : x ∈ (iterState strategy P m').queue :=
      ih (fun k hk => hprev k (Nat.lt_succ_of_lt hk))
        (fun t ht => hno t (Nat.lt_succ_of_lt ht))
    rw [iterState, Function.iterate_succ_apply']
    change x ∈ (bbStep strategy P (iterState strategy P m')).queue
    obtain ⟨v', rest', hp', hperm', _⟩ := popNode_spec strategy (hprev m' (Nat.lt_succ_self m'))
    rw [bbStep_def, hp']
    rcases List.mem_cons.mp (hperm'.subset hx_m') with rfl | hx_rest
    · exact absurd hp' (hno m' (Nat.lt_succ_self m') rest')
    · exact List.mem_append_left _ hx_rest

private lemma iterState_lub_antitone (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    (iterState strategy P k).lub ≤ (iterState strategy P j).lub := by
  induction hjk with
  | refl => exact le_rfl
  | @step m' _ ih =>
    refine le_trans ?_ ih
    rw [iterState, Function.iterate_succ_apply']
    change (bbStep strategy P (iterState strategy P m')).lub ≤ (iterState strategy P m').lub
    cases hpop : popNode strategy (iterState strategy P m').queue with
    | none => simp [bbStep_def, hpop]
    | some vw =>
      simp only [bbStep_def, hpop]
      exact updateBestUB_le_init _ _ _

private lemma iterState_expanded_eq (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) (k : ℕ) :
    ∀ v ∈ (iterState strategy P k).expanded,
      ∃ j < k, ∃ rest, popNode strategy (iterState strategy P j).queue = some (v, rest) := by
  induction k with
  | zero => intro v hv; simp [iterState, initBBState_def] at hv
  | succ k ih =>
    intro v hv
    rw [iterState, Function.iterate_succ_apply'] at hv
    change v ∈ (bbStep strategy P (iterState strategy P k)).expanded at hv
    cases hpop : popNode strategy (iterState strategy P k).queue with
    | none =>
      simp only [bbStep_def, hpop] at hv
      obtain ⟨j, hj, rest, hp⟩ := ih v hv
      exact ⟨j, Nat.lt_succ_of_lt hj, rest, hp⟩
    | some vw =>
      simp only [bbStep_def, hpop, List.mem_cons] at hv
      rcases hv with rfl | hv_old
      · exact ⟨k, Nat.lt_succ_self k, vw.2, hpop⟩
      · obtain ⟨j, hj, rest, hp⟩ := ih v hv_old
        exact ⟨j, Nat.lt_succ_of_lt hj, rest, hp⟩

private lemma iterState_expanded_mono (strategy : SelectionStrategy) {n m : ℕ} [NeZero m]
    (P : Fin n → Fin m → ℕ) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) :
    ∀ x ∈ (iterState strategy P t₁).expanded, x ∈ (iterState strategy P t₂).expanded := by
  induction h12 with
  | refl => intro x hx; exact hx
  | @step m' _ ihm =>
    intro x hx
    rw [iterState, Function.iterate_succ_apply']
    change x ∈ (bbStep strategy P (iterState strategy P m')).expanded
    cases hp : popNode strategy (iterState strategy P m').queue with
    | none => simp [bbStep_def, hp, ihm x hx]
    | some vw => simp [bbStep_def, hp, ihm x hx]

private def QueueDepthMono {n m : ℕ} (q : List (BBNode n m)) : Prop :=
  q.Pairwise (fun u₁ u₂ => u₁.fixedList.length ≤ u₂.fixedList.length) ∧
  match q with
  | [] => True
  | h :: _ => ∀ u ∈ q, u.fixedList.length ≤ h.fixedList.length + 1

private lemma queueDepthMono_bfs_step {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {s : BBState n m} (hmono : QueueDepthMono s.queue) :
    QueueDepthMono (bbStep .breadthFirst P s).queue := by
  cases hq : s.queue with
  | nil =>
    have hpop : popNode .breadthFirst s.queue = none := by simp [popNode_def, hq]
    have hstep : (bbStep .breadthFirst P s).queue = s.queue := by simp [bbStep_def, hpop]
    rw [hstep]
    exact hmono
  | cons v rest =>
    have hpop : popNode .breadthFirst s.queue = some (v, rest) := by simp [popNode_def, hq]
    rw [hq] at hmono
    obtain ⟨hpw, hle_head⟩ := hmono
    have hv_le_rest : ∀ u ∈ rest, v.fixedList.length ≤ u.fixedList.length :=
      (List.pairwise_cons.mp hpw).1
    have hrest_pw : rest.Pairwise (fun u₁ u₂ => u₁.fixedList.length ≤ u₂.fixedList.length) :=
      (List.pairwise_cons.mp hpw).2
    have hrest_le : ∀ u ∈ rest, u.fixedList.length ≤ v.fixedList.length + 1 :=
      fun u hu => hle_head u (List.mem_cons_of_mem _ hu)
    set lub' := (updateBestUB s.lub s.bestSched (expandChildren P v)).1
    set unpruned := (expandChildren P v).filter (fun c => decide (c.lb ≤ lub'))
    have hunpr_depth : ∀ c ∈ unpruned, c.fixedList.length = v.fixedList.length + 1 := by
      intro c hc
      have hc' := (List.mem_filter.mp hc).1
      cases hbr : v.branchJob? with
      | none => simp [expandChildren_def, hbr] at hc'
      | some jStar =>
        simp only [expandChildren_def, hbr, List.mem_map] at hc'
        obtain ⟨i, _, rfl⟩ := hc'
        rfl
    have hstep_q : (bbStep .breadthFirst P s).queue = rest ++ unpruned := by
      simp [bbStep_def, hpop, lub', unpruned]
    rw [hstep_q]
    refine ⟨?_, ?_⟩
    · refine List.pairwise_append.mpr ⟨hrest_pw, ?_, ?_⟩
      · exact List.pairwise_of_forall_mem_list fun c₁ hc₁ c₂ hc₂ => by
          rw [hunpr_depth c₁ hc₁, hunpr_depth c₂ hc₂]
      · intro u hu c hc
        rw [hunpr_depth c hc]
        exact hrest_le u hu
    · cases hrest : rest with
      | nil =>
        cases hunpr : unpruned with
        | nil => trivial
        | cons c cs =>
          intro u hu
          have hu' : u ∈ unpruned := by simpa [hunpr] using hu
          have hc' : c ∈ unpruned := by simp [hunpr]
          rw [hunpr_depth u hu', hunpr_depth c hc']
          omega
      | cons h ts =>
        intro u hu
        have hv_le_h : v.fixedList.length ≤ h.fixedList.length :=
          hv_le_rest h (by simp [hrest])
        rcases List.mem_append.mp hu with hu_r | hu_u
        · have hu_r' : u ∈ rest := by simpa [hrest] using hu_r
          exact le_trans (hrest_le u hu_r') (Nat.add_le_add_right hv_le_h 1)
        · rw [hunpr_depth u hu_u]
          exact Nat.add_le_add_right hv_le_h 1

private lemma iterState_bfs_depthMono {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ) (k : ℕ) :
    QueueDepthMono (iterState .breadthFirst P k).queue := by
  induction k with
  | zero =>
    simp [iterState, initBBState_def, QueueDepthMono]
  | succ k ih =>
    rw [iterState, Function.iterate_succ_apply']
    exact queueDepthMono_bfs_step P ih

private lemma bfs_node_expanded_before_depth {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {k D : ℕ} (hk_head : ∀ z ∈ (iterState .breadthFirst P k).queue, D ≤ z.fixedList.length)
    {j : ℕ} (hj : j ≤ k) {u : BBNode n m} (hu_q : u ∈ (iterState .breadthFirst P j).queue)
    (hu_depth : u.fixedList.length < D) :
    ∃ t < k, j ≤ t ∧
      ∃ rest, popNode .breadthFirst (iterState .breadthFirst P t).queue = some (u, rest) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    exact absurd (hk_head u hu_q) (not_le.mpr hu_depth)
  | @of_succ j' hle ih =>
    cases hq' : (iterState .breadthFirst P j').queue with
    | nil =>
      rw [hq'] at hu_q
      simp at hu_q
    | cons v rest =>
      rw [hq'] at hu_q
      rcases List.mem_cons.mp hu_q with rfl | hu_rest
      · exact ⟨j', hle, le_rfl, rest, by rw [hq']; rfl⟩
      · have hu_next : u ∈ (iterState .breadthFirst P (j' + 1)).queue := by
          rw [iterState, Function.iterate_succ_apply']
          change u ∈ (bbStep .breadthFirst P (iterState .breadthFirst P j')).queue
          have hpop : popNode .breadthFirst (iterState .breadthFirst P j').queue =
              some (v, rest) := by
            rw [hq']
            rfl
          simp [bbStep_def, hpop, hu_rest]
        obtain ⟨t, ht_lt, hjt, rest', hpop'⟩ := ih hu_next
        exact ⟨t, ht_lt, Nat.le_of_succ_le hjt, rest', hpop'⟩

private lemma isTreeNode_ancestor {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {z : BBNode n m} (hz : IsTreeNode P z) :
    ∀ d ≤ z.fixedList.length,
      IsTreeNode P (mkBBNode P (z.fixedList.drop (z.fixedList.length - d))) := by
  induction hz with
  | root =>
    intro d hd
    have hd0 : d = 0 := by simpa using hd
    subst hd0
    simpa using IsTreeNode.root
  | @child u jStar hu hbr i ih =>
    intro d hd
    have hlen : (mkBBNode P ((jStar, i) :: u.fixedList)).fixedList.length =
        u.fixedList.length + 1 := rfl
    rw [hlen] at hd ⊢
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · simpa using IsTreeNode.child hu hbr i
    · have hd' : d ≤ u.fixedList.length := Nat.lt_succ_iff.mp hlt
      have hsub : u.fixedList.length + 1 - d = (u.fixedList.length - d) + 1 := by omega
      have hdrop : ((jStar, i) :: u.fixedList).drop (u.fixedList.length + 1 - d) =
          u.fixedList.drop (u.fixedList.length - d) := by
        rw [hsub, List.drop_succ_cons]
      simpa [hdrop] using ih d hd'

private lemma ancestor_step_child {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {z : BBNode n m} (hz : IsTreeNode P z) :
    ∀ d < z.fixedList.length,
      ∃ jStar i,
        (mkBBNode P (z.fixedList.drop (z.fixedList.length - d))).branchJob? = some jStar ∧
        mkBBNode P (z.fixedList.drop (z.fixedList.length - (d + 1))) =
          mkBBNode P ((jStar, i) ::
            (mkBBNode P (z.fixedList.drop (z.fixedList.length - d))).fixedList) := by
  induction hz with
  | root =>
    intro d hd
    simp at hd
  | @child u jStar hu hbr i ih =>
    intro d hd
    have hlen : (mkBBNode P ((jStar, i) :: u.fixedList)).fixedList.length =
        u.fixedList.length + 1 := rfl
    rw [hlen] at hd ⊢
    rcases Nat.lt_trichotomy d u.fixedList.length with hlt | rfl | hgt
    · have hsub1 : u.fixedList.length + 1 - d = (u.fixedList.length - d) + 1 := by omega
      have hsub2 : u.fixedList.length + 1 - (d + 1) =
          (u.fixedList.length - (d + 1)) + 1 := by omega
      simpa [hsub1, hsub2] using ih d hlt
    · have hdrop1 : ((jStar, i) :: u.fixedList).drop
          (u.fixedList.length + 1 - u.fixedList.length) = u.fixedList := by
        have h1 : u.fixedList.length + 1 - u.fixedList.length = 1 := by omega
        rw [h1]
        rfl
      have hdrop2 : ((jStar, i) :: u.fixedList).drop
          (u.fixedList.length + 1 - (u.fixedList.length + 1)) = (jStar, i) :: u.fixedList := by
        rw [Nat.sub_self]
        rfl
      simp only [mkBBNode_fixedList] at hdrop1 hdrop2 ⊢
      rw [hdrop1, hdrop2, ← hu.eq_mkBBNode]
      exact ⟨jStar, i, hbr, rfl⟩
    · omega

private lemma ancestor_lb_mono {n m : ℕ} [NeZero m] {P : Fin n → Fin m → ℕ}
    {z : BBNode n m} (hz : IsTreeNode P z) :
    ∀ d₁ d₂, d₁ ≤ d₂ → d₂ ≤ z.fixedList.length →
      (mkBBNode P (z.fixedList.drop (z.fixedList.length - d₁))).lb ≤
        (mkBBNode P (z.fixedList.drop (z.fixedList.length - d₂))).lb := by
  intro d₁ d₂ h12 h2z
  induction h12 with
  | refl => exact le_rfl
  | @step d' hle ih =>
    have hd'_lt : d' < z.fixedList.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self d') h2z
    refine le_trans (ih (le_of_lt hd'_lt)) ?_
    obtain ⟨jStar, i, hbr, hchild⟩ := ancestor_step_child hz d' hd'_lt
    rw [hchild]
    set anc := mkBBNode P (z.fixedList.drop (z.fixedList.length - d'))
    have hanc_tree : IsTreeNode P anc := isTreeNode_ancestor hz d' (le_of_lt hd'_lt)
    have hjStar_unfixed : jStar ∉ anc.fixedJobs :=
      not_mem_fixedJobs_of_branchJob? hanc_tree hbr
    have hle_lb := subproblemLB_child_le P anc.fixedList jStar hjStar_unfixed i
    simpa [anc] using hle_lb

/-- Processed-node bound for $A^{\mathrm{BFS\text{-}unrel}}_\varepsilon$ (breadth-first
selection): for every `ε > 0`, `unrelBFSBB P ε` processes at most `m ^ Nat.floor (m^2 / ε)`
nodes. -/
theorem unrelBFSBB_processedNodes_le {n m : ℕ} [NeZero m] (P : Fin n → Fin m → ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (unrelBFSBB P ε).processedNodes ≤ m ^ Nat.floor ((m : ℝ) ^ 2 / ε) := by
  set D := Nat.floor ((m : ℝ) ^ 2 / ε)
  by_cases hD0 : D = 0
  · have hlt1 : (m : ℝ) ^ 2 / ε < 1 := by
      by_contra! hge
      have hle : 1 ≤ D := Nat.le_floor (by exact_mod_cast hge)
      omega
    have hm2_lt : (m : ℝ) ^ 2 < ε := (div_lt_one hε).mp hlt1
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
      nlinarith
    have hroot : ((mkBBNode P []).ub : ℝ) ≤ (1 + ε) * ((mkBBNode P []).lb : ℝ) := by
      have h1 := root_ub_le_mul_lb P
      have hlb_nn : (0 : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [unrelBFSBB_processedNodes P ε, runBBLoop_stop_at_root .breadthFirst P hroot]
    simp [initBBState_def, hD0]
  · have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD0
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm2
    · exact absurd (NeZero.pos m) (by omega)
    · have hroot : ((mkBBNode P []).ub : ℝ) ≤ (1 + ε) * ((mkBBNode P []).lb : ℝ) := by
        have h1 := single_machine_root_ub_le_lb P
        have hlb_nn : (0 : ℝ) ≤ ((mkBBNode P []).lb : ℝ) := Nat.cast_nonneg _
        nlinarith
      rw [unrelBFSBB_processedNodes P ε, runBBLoop_stop_at_root .breadthFirst P hroot]
      simp [initBBState_def]
    · have hm_ge2 : 2 ≤ m := hm2
      obtain ⟨K_bfs, hbfs_eq, hbfs_prev⟩ := exists_iter_eq_runBBLoop .breadthFirst P ε
      obtain ⟨K_best, hbest_eq, hbest_prev⟩ := exists_iter_eq_runBBLoop .bestFirst P ε
      set bfsFinal := iterState .breadthFirst P K_bfs
      set bestFinal := iterState .bestFirst P K_best
      have hinv_bfs := iterState_inv .breadthFirst P K_bfs
      have hinv_best := iterState_inv .bestFirst P K_best
      have hbest_depth : ∀ u ∈ bestFinal.expanded, u.fixedList.length < D := by
        have h := bestFirst_expanded_depth_lt P hε
        rw [hbest_eq] at h
        exact h
      have hbfs_depth : ∀ u ∈ bfsFinal.expanded, u.fixedList.length < D := by
        by_contra! hex_bad
        obtain ⟨u₀, hu₀_exp, hu₀_ge⟩ := hex_bad
        have hpred : ∃ k : ℕ, k < K_bfs ∧
            ∃ v rest, popNode .breadthFirst (iterState .breadthFirst P k).queue = some (v, rest) ∧
              D ≤ v.fixedList.length := by
          obtain ⟨j, hj, rest, hpop⟩ := iterState_expanded_eq .breadthFirst P K_bfs u₀ hu₀_exp
          exact ⟨j, hj, u₀, rest, hpop, hu₀_ge⟩
        classical
        let k := Nat.find hpred
        have hk_spec := Nat.find_spec hpred
        obtain ⟨hk_lt, v_k, rest_k, hpop_k, hvk_ge⟩ := hk_spec
        have hq_k : (iterState .breadthFirst P k).queue = v_k :: rest_k := by
          cases hq : (iterState .breadthFirst P k).queue with
          | nil =>
            have hpop_none : popNode .breadthFirst (iterState .breadthFirst P k).queue = none := by
              rw [hq]; rfl
            rw [hpop_none] at hpop_k
            contradiction
          | cons hd tl =>
            have hpop_some : popNode .breadthFirst (iterState .breadthFirst P k).queue =
                some (hd, tl) := by
              rw [hq]; rfl
            rw [hpop_some] at hpop_k
            obtain ⟨rfl, rfl⟩ := Option.some.inj hpop_k
            rfl
        have hk_pos : 0 < k := by
          by_contra! hk0
          have hk0' : k = 0 := by omega
          rw [hk0'] at hq_k
          simp only [iterState, Function.iterate_zero_apply, initBBState_def,
            List.cons.injEq] at hq_k
          rw [← hq_k.1] at hvk_ge
          simp at hvk_ge
          omega
        have hk_head : ∀ z ∈ (iterState .breadthFirst P k).queue, D ≤ z.fixedList.length := by
          intro z hz
          obtain ⟨hpw, _⟩ := iterState_bfs_depthMono P k
          rw [hq_k] at hpw hz
          rcases List.mem_cons.mp hz with rfl | hz_rest
          · exact hvk_ge
          · exact le_trans hvk_ge ((List.pairwise_cons.mp hpw).1 z hz_rest)
        set state_k := iterState .breadthFirst P k
        have hinv_k := iterState_inv .breadthFirst P k
        obtain ⟨hne_k, hgap_k⟩ := hbfs_prev k hk_lt
        have hlub_le : state_k.lub ≤ bestFinal.lub := by
          rcases hinv_best.lub_achieved with hroot | ⟨w, hw_exp, jStar, i, hbr, hach⟩
          · rw [hroot]
            have h0 : (iterState .breadthFirst P 0).lub = (mkBBNode P []).ub := rfl
            rw [← h0]
            exact iterState_lub_antitone .breadthFirst P (Nat.zero_le k)
          · have hw_tree := hinv_best.expanded_tree w hw_exp
            have hw_len : w.fixedList.length < D := hbest_depth w hw_exp
            let r := w.fixedList.length
            let anc := fun d : ℕ => mkBBNode P (w.fixedList.drop (r - d))
            have hanc_0 : anc 0 = mkBBNode P [] := by
              simp [anc, r]
            have hanc_r : anc r = w := by
              simp [anc, r, ← hw_tree.eq_mkBBNode]
            by_cases hall_exp : ∀ d ≤ r, ∃ t < k, ∃ rest',
                popNode .breadthFirst (iterState .breadthFirst P t).queue = some (anc d, rest')
            · obtain ⟨t, ht_lt, rest', hpop_t⟩ := hall_exp r le_rfl
              rw [hanc_r] at hpop_t
              have hstep_lub : (iterState .breadthFirst P (t + 1)).lub ≤
                  (mkBBNode P ((jStar, i) :: w.fixedList)).ub := by
                rw [iterState, Function.iterate_succ_apply']
                change (bbStep .breadthFirst P (iterState .breadthFirst P t)).lub ≤ _
                simp only [bbStep_def, hpop_t]
                refine updateBestUB_le_of_mem _ _ ?_
                simp only [expandChildren_def, hbr, List.mem_map]
                exact ⟨i, List.mem_finRange i, rfl⟩
              rw [hach]
              exact le_trans (iterState_lub_antitone .breadthFirst P ht_lt) hstep_lub
            · push Not at hall_exp
              set d_bad := Nat.find hall_exp
              have hd_bad_spec := Nat.find_spec hall_exp
              obtain ⟨hd_bad_le, hd_bad_not⟩ := hd_bad_spec
              have hd_bad_pos : 0 < d_bad := by
                by_contra! hd0
                have hd0' : d_bad = 0 := by omega
                apply hd_bad_not 0 hk_pos []
                have h0 : (iterState .breadthFirst P 0).queue = [anc 0] := by
                  simp [iterState, initBBState_def, hanc_0]
                have hanc_eq : anc (Nat.find hall_exp) = anc 0 := by
                  change anc d_bad = anc 0
                  rw [hd0']
                rw [h0, hanc_eq]
                rfl
              have hd_prev_lt : d_bad - 1 < r := by omega
              have hd_prev_ex : ∃ t < k, ∃ rest',
                  popNode .breadthFirst (iterState .breadthFirst P t).queue =
                    some (anc (d_bad - 1), rest') := by
                by_contra! hno
                exact Nat.find_min hall_exp (Nat.sub_lt hd_bad_pos Nat.zero_lt_one)
                  ⟨le_of_lt hd_prev_lt, hno⟩
              obtain ⟨t, ht_lt, rest', hpop_t⟩ := hd_prev_ex
              obtain ⟨jS, iS, hbrS, hchildS⟩ := ancestor_step_child hw_tree (d_bad - 1) hd_prev_lt
              have hd_succ : d_bad - 1 + 1 = d_bad := Nat.sub_add_cancel hd_bad_pos
              rw [hd_succ] at hchildS
              have hanc_child : anc d_bad ∈ expandChildren P (anc (d_bad - 1)) := by
                dsimp only [anc, r]
                rw [hchildS]
                simp only [expandChildren_def, hbrS, List.mem_map]
                exact ⟨iS, List.mem_finRange iS, rfl⟩
              set lub_t := (updateBestUB (iterState .breadthFirst P t).lub
                (iterState .breadthFirst P t).bestSched
                (expandChildren P (anc (d_bad - 1)))).1
              have hlub_t_eq : lub_t = (iterState .breadthFirst P (t + 1)).lub := by
                rw [iterState, Function.iterate_succ_apply']
                change lub_t = (bbStep .breadthFirst P (iterState .breadthFirst P t)).lub
                rw [bbStep_def, hpop_t]
              have hpruned : ¬ (anc d_bad).lb ≤ lub_t := by
                intro hle_lub
                have hin_q : anc d_bad ∈ (iterState .breadthFirst P (t + 1)).queue := by
                  rw [iterState, Function.iterate_succ_apply']
                  change anc d_bad ∈ (bbStep .breadthFirst P (iterState .breadthFirst P t)).queue
                  simp only [bbStep_def, hpop_t, List.mem_append, List.mem_filter]
                  exact Or.inr ⟨hanc_child, decide_eq_true hle_lub⟩
                have hlen_bad : (anc d_bad).fixedList.length < D := by
                  have hsub_len : (w.fixedList.drop (r - d_bad)).length = d_bad := by
                    simp only [List.length_drop]
                    omega
                  have hanc_len : (anc d_bad).fixedList.length = d_bad := by
                    simp [anc, hsub_len]
                  omega
                obtain ⟨t', ht'_lt, _, rest'', hpop''⟩ :=
                  bfs_node_expanded_before_depth P hk_head (Nat.succ_le_of_lt ht_lt) hin_q hlen_bad
                exact hd_bad_not t' ht'_lt rest'' hpop''
              have hlt_lub : state_k.lub < (anc d_bad).lb := by
                have h1 : state_k.lub ≤ (iterState .breadthFirst P (t + 1)).lub :=
                  iterState_lub_antitone .breadthFirst P ht_lt
                have h2 : lub_t < (anc d_bad).lb := not_le.mp hpruned
                linarith
              have hmono_lb := ancestor_lb_mono hw_tree d_bad r hd_bad_le le_rfl
              have hanc_r' : mkBBNode P (w.fixedList.drop (w.fixedList.length - r)) = w := hanc_r
              rw [hanc_r'] at hmono_lb
              change (anc d_bad).lb ≤ w.lb at hmono_lb
              have hchild_lb : w.lb ≤ (mkBBNode P ((jStar, i) :: w.fixedList)).lb := by
                have hjStar_unfixed : jStar ∉ fixedJobSet w.fixedList := by
                  have h := not_mem_fixedJobs_of_branchJob? hw_tree hbr
                  rwa [show w.fixedJobs = fixedJobSet w.fixedList by cases hw_tree <;> rfl] at h
                have hle := subproblemLB_child_le P w.fixedList jStar hjStar_unfixed i
                have heq : w.lb = subproblemLB P (fixedJobSet w.fixedList)
                    (pathOverhead P w.fixedList) := by cases hw_tree <;> rfl
                rwa [heq]
              have hchild_lb_ub : (mkBBNode P ((jStar, i) :: w.fixedList)).lb ≤
                  (mkBBNode P ((jStar, i) :: w.fixedList)).ub :=
                mkBBNode_lb_le_ub P ((jStar, i) :: w.fixedList)
                  (IsTreeNode.child hw_tree hbr i).nodup
              rw [hach]
              omega
        obtain ⟨z_min, hz_mem, hz_llb⟩ := hinv_k.llb_spec hne_k
        have hz_tree := hinv_k.queue_tree z_min hz_mem
        let dz := z_min.fixedList.length
        let anc := fun d : ℕ => mkBBNode P (z_min.fixedList.drop (dz - d))
        have hanc_0 : anc 0 = mkBBNode P [] := by simp [anc, dz]
        have hanc_dz : anc dz = z_min := by
          simp [anc, dz, ← hz_tree.eq_mkBBNode]
        let Eval : ℕ → Prop := fun d =>
          d = 0 ∨ ∃ t < K_best, ∃ rest',
            popNode .bestFirst (iterState .bestFirst P t).queue = some (anc (d - 1), rest')
        have hEval_0 : Eval 0 := Or.inl rfl
        have hEval_le : ∀ d, Eval d → d ≤ dz := by
          rintro d (rfl | ⟨t, ht_lt, _, hpop_t⟩)
          · exact Nat.zero_le dz
          · have hinv_t := iterState_inv .bestFirst P t
            have hmem_t : anc (d - 1) ∈ (iterState .bestFirst P t).queue := by
              have hne_t : (iterState .bestFirst P t).queue ≠ [] := (hbest_prev t ht_lt).1
              obtain ⟨v', rest', hp', hperm', _⟩ := popNode_spec .bestFirst hne_t
              rw [hpop_t] at hp'
              obtain ⟨rfl, rfl⟩ := Option.some.inj hp'
              exact hperm'.symm.subset List.mem_cons_self
            by_contra! hgt
            have hd1 : dz ≤ d - 1 := by omega
            have hsub0 : dz - (d - 1) = 0 := Nat.sub_eq_zero_of_le hd1
            have hanc_eq : anc (d - 1) = z_min := by
              simp [anc, hsub0, ← hz_tree.eq_mkBBNode]
            rw [hanc_eq] at hmem_t
            have hz_exp : z_min ∈ bestFinal.expanded := by
              have hstep_mem : z_min ∈ (iterState .bestFirst P (t + 1)).expanded := by
                rw [iterState, Function.iterate_succ_apply']
                change z_min ∈ (bbStep .bestFirst P (iterState .bestFirst P t)).expanded
                rw [hanc_eq] at hpop_t
                simp [bbStep_def, hpop_t]
              exact iterState_expanded_mono .bestFirst P (Nat.succ_le_of_lt ht_lt) z_min hstep_mem
            have hz_lt_D := hbest_depth z_min hz_exp
            have hz_ge_D := hk_head z_min hz_mem
            omega
        have hex_d : ∃ d, Eval d ∧ ∀ d', Eval d' → d' ≤ d := by
          have hne_S : (Finset.filter Eval (Finset.range (dz + 1))).Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ dz), hEval_0⟩⟩
          let d_max := (Finset.filter Eval (Finset.range (dz + 1))).max' hne_S
          refine ⟨d_max, (Finset.mem_filter.mp (Finset.max'_mem _ hne_S)).2, fun d' hd' => ?_⟩
          exact Finset.le_max' _ d' (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hEval_le d' hd')), hd'⟩)
        obtain ⟨d_max, hd_max_eval, hd_max_ge⟩ := hex_d
        have hd_max_le : d_max ≤ dz := hEval_le d_max hd_max_eval
        have hnot_pop : ∀ t < K_best, ∀ rest',
            popNode .bestFirst (iterState .bestFirst P t).queue ≠ some (anc d_max, rest') := by
          intro t ht rest' hpop_t
          have hexp_d : anc d_max ∈ bestFinal.expanded := by
            have hstep_mem : anc d_max ∈ (iterState .bestFirst P (t + 1)).expanded := by
              rw [iterState, Function.iterate_succ_apply']
              change anc d_max ∈ (bbStep .bestFirst P (iterState .bestFirst P t)).expanded
              simp [bbStep_def, hpop_t]
            exact iterState_expanded_mono .bestFirst P (Nat.succ_le_of_lt ht) _ hstep_mem
          have hd_lt_D := hbest_depth (anc d_max) hexp_d
          have hanc_len : (anc d_max).fixedList.length = d_max := by
            simp only [anc, mkBBNode_fixedList, List.length_drop]
            omega
          have hz_ge_D := hk_head z_min hz_mem
          have hd_lt_dz : d_max < dz := by omega
          have hEval_succ : Eval (d_max + 1) :=
            Or.inr ⟨t, ht, rest', by simpa using hpop_t⟩
          have hle_succ := hd_max_ge (d_max + 1) hEval_succ
          omega
        have hstay_in_q : ∀ t₀ ≤ K_best, ∀ x ∈ (iterState .bestFirst P t₀).queue,
            (∀ t < K_best, ∀ rest',
              popNode .bestFirst (iterState .bestFirst P t).queue ≠ some (x, rest')) →
            x ∈ bestFinal.queue :=
          fun _ ht₀ _ hx hno =>
            stay_in_queue_of_not_popped .bestFirst P (fun m' hm' => (hbest_prev m' hm').1)
              ht₀ hx hno
        have hmono_z : (anc d_max).lb ≤ z_min.lb := by
          have h := ancestor_lb_mono hz_tree d_max dz hd_max_le le_rfl
          have hanc_dz' : mkBBNode P (z_min.fixedList.drop (z_min.fixedList.length - dz)) = z_min :=
            hanc_dz
          rw [hanc_dz'] at h
          exact h
        have hgap_final : (state_k.lub : ℝ) ≤ (1 + ε) * (state_k.llb : ℝ) := by
          have hllb_nn : (0 : ℝ) ≤ (state_k.llb : ℝ) := Nat.cast_nonneg _
          have hbase_gap : d_max = 0 → (state_k.lub : ℝ) ≤ (1 + ε) * (state_k.llb : ℝ) := by
            intro hd0
            subst hd0
            have hmem_0 : anc 0 ∈ (iterState .bestFirst P 0).queue := by
              simp [iterState, initBBState_def, hanc_0]
            have hmem_f := hstay_in_q 0 (Nat.zero_le K_best) (anc 0) hmem_0 hnot_pop
            have hq_ne : bestFinal.queue ≠ [] := List.ne_nil_of_mem hmem_f
            have hstop_best : (bestFinal.lub : ℝ) ≤ (1 + ε) * (bestFinal.llb : ℝ) := by
              have hrun := runBBLoop_inv .bestFirst P ε (initBBState P) (initBBState_inv P)
              rw [hbest_eq] at hrun
              exact hrun.2.resolve_left hq_ne
            have hllb_best : bestFinal.llb ≤ (anc 0).lb := hinv_best.llb_le (anc 0) hmem_f
            have h1 : (state_k.lub : ℝ) ≤ (bestFinal.lub : ℝ) := Nat.cast_le.mpr hlub_le
            have h2 : (bestFinal.llb : ℝ) ≤ (state_k.llb : ℝ) := by
              rw [← hz_llb]
              exact Nat.cast_le.mpr (le_trans hllb_best hmono_z)
            nlinarith
          rcases hd_max_eval with rfl | ⟨t, ht, rest', hpop_t⟩
          · exact hbase_gap rfl
          · by_cases hd0 : d_max = 0
            · exact hbase_gap hd0
            · have hd_max_pos : 0 < d_max := Nat.pos_of_ne_zero hd0
              have hd_prev_lt : d_max - 1 < dz := by omega
              obtain ⟨jS, iS, hbrS, hchildS⟩ :=
                ancestor_step_child hz_tree (d_max - 1) hd_prev_lt
              have hd_succ : d_max - 1 + 1 = d_max := Nat.sub_add_cancel hd_max_pos
              rw [hd_succ] at hchildS
              have hanc_child : anc d_max ∈ expandChildren P (anc (d_max - 1)) := by
                dsimp only [anc, dz]
                rw [hchildS]
                simp only [expandChildren_def, hbrS, List.mem_map]
                exact ⟨iS, List.mem_finRange iS, rfl⟩
              set lub_t := (updateBestUB (iterState .bestFirst P t).lub
                (iterState .bestFirst P t).bestSched
                (expandChildren P (anc (d_max - 1)))).1
              have hlub_t_eq : lub_t = (iterState .bestFirst P (t + 1)).lub := by
                rw [iterState, Function.iterate_succ_apply']
                change lub_t = (bbStep .bestFirst P (iterState .bestFirst P t)).lub
                rw [bbStep_def, hpop_t]
              by_cases hpr : (anc d_max).lb ≤ lub_t
              · have hin_q : anc d_max ∈ (iterState .bestFirst P (t + 1)).queue := by
                  rw [iterState, Function.iterate_succ_apply']
                  change anc d_max ∈ (bbStep .bestFirst P (iterState .bestFirst P t)).queue
                  simp only [bbStep_def, hpop_t, List.mem_append, List.mem_filter]
                  exact Or.inr ⟨hanc_child, decide_eq_true hpr⟩
                have hmem_f := hstay_in_q (t + 1) (Nat.succ_le_of_lt ht)
                  (anc d_max) hin_q hnot_pop
                have hq_ne : bestFinal.queue ≠ [] := List.ne_nil_of_mem hmem_f
                have hstop_best : (bestFinal.lub : ℝ) ≤ (1 + ε) * (bestFinal.llb : ℝ) := by
                  have hrun := runBBLoop_inv .bestFirst P ε (initBBState P) (initBBState_inv P)
                  rw [hbest_eq] at hrun
                  exact hrun.2.resolve_left hq_ne
                have hllb_best : bestFinal.llb ≤ (anc d_max).lb :=
                  hinv_best.llb_le (anc d_max) hmem_f
                have h1 : (state_k.lub : ℝ) ≤ (bestFinal.lub : ℝ) := Nat.cast_le.mpr hlub_le
                have h2 : (bestFinal.llb : ℝ) ≤ (state_k.llb : ℝ) := by
                  rw [← hz_llb]
                  exact Nat.cast_le.mpr (le_trans hllb_best hmono_z)
                nlinarith
              · have hlt_lub : bestFinal.lub < (anc d_max).lb := by
                  have h1 : bestFinal.lub ≤ (iterState .bestFirst P (t + 1)).lub :=
                    iterState_lub_antitone .bestFirst P ht
                  have h2 : lub_t < (anc d_max).lb := not_le.mp hpr
                  linarith
                have h1 : state_k.lub < state_k.llb := by
                  rw [← hz_llb]
                  exact lt_of_le_of_lt hlub_le (lt_of_lt_of_le hlt_lub hmono_z)
                have h1' : (state_k.lub : ℝ) < (state_k.llb : ℝ) := Nat.cast_lt.mpr h1
                nlinarith
        exact hgap_k hgap_final
      have hlen_f := card_expanded_le_of_depth_lt P bfsFinal.expanded hinv_bfs.expanded_nodup
        hinv_bfs.expanded_tree hbfs_depth
      rw [unrelBFSBB_processedNodes P ε, hbfs_eq]
      change bfsFinal.processedNodes ≤ m ^ D
      rw [hinv_bfs.processed_eq]
      exact le_trans (Nat.add_le_add_left hlen_f 1) (one_add_sum_pow_le hm_ge2 hD_pos)

/-! ### Benchmark Witness -/

/-- Benchmark 3-job, 2-machine natural-number processing time matrix. -/
def benchmarkNatP : Fin 3 → Fin 2 → ℕ
  | 0, 0 => 2
  | 0, 1 => 2
  | 1, 0 => 3
  | 1, 1 => 10
  | 2, 0 => 10
  | 2, 1 => 2

/-- Non-degenerate 3-job, 2-machine witness verifying that `unrelBB` and `unrelBFSBB` with
`ε = 1 / 2` return valid schedules satisfying both the `(1 + ε)`-approximation guarantee and the
`2 ^ ⌊4 / (1/2)⌋ = 2 ^ 8` processed-node bound. -/
theorem benchmark_unrelBB_witness :
    let resBest := unrelBB benchmarkNatP (1 / 2 : ℝ)
    let resBFS := unrelBFSBB benchmarkNatP (1 / 2 : ℝ)
    makespan (castProc benchmarkNatP) 0 resBest.schedule ≤
      (1 + (1 / 2 : ℝ)) * optMakespan (castProc benchmarkNatP) 0 ∧
    resBest.processedNodes ≤ 2 ^ Nat.floor ((2 : ℝ) ^ 2 / (1 / 2 : ℝ)) ∧
    makespan (castProc benchmarkNatP) 0 resBFS.schedule ≤
      (1 + (1 / 2 : ℝ)) * optMakespan (castProc benchmarkNatP) 0 ∧
    resBFS.processedNodes ≤ 2 ^ Nat.floor ((2 : ℝ) ^ 2 / (1 / 2 : ℝ)) := by
  refine ⟨unrelBB_approx benchmarkNatP (by norm_num),
    unrelBB_processedNodes_le benchmarkNatP (by norm_num),
    unrelBFSBB_approx benchmarkNatP (by norm_num),
    unrelBFSBB_processedNodes_le benchmarkNatP (by norm_num)⟩

end Papers.arxiv_2504_15885
