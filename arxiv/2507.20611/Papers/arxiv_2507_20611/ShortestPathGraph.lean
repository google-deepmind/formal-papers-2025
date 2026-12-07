module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v2), https://arxiv.org/abs/2507.20611v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.ShortestPath
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2507_20611.ExternalOrder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Layered Shortest-Path Graph and Path-to-Schedule Soundness

Formalization of the layered card digraph `G = (V, E)` of Section 4 (`algorithm.tex`) from Leib,
Heller, and Kühn (`arXiv:2507.20611v2`), together with its polynomial `O(kHat * N_0 * N_1)` vertex
bound, arc-weight conservativity via `Quiver.IsConservativeWeight`, and forward path-to-schedule
soundness.

## Main declarations

- `colorJobs`, `sortedColorJobs`: temperature-sorted monochromatic job chains
  `p_1^c, ..., p_{N_c}^c`.
- `ScheduleGraphVertex`, `ScheduleGraphEdge`, `scheduleEdgeWeight`: layered card digraph
  `G = (V, E)` with entry layer `0`, `kHat - 1` white/black card layers, exit graphs, layer sinks
  `t_l`, and global target `t`.
- `scheduleGraphVertex_card`, `scheduleGraphVertex_card_le`: exact vertex count and polynomial
  `O(kHat * N^2)` bound.
- `scheduleGraph_isConservativeWeight`: conservativity (`Quiver.IsConservativeWeight`) of the
  nonnegative arc weights.
- `edgeJobs`, `pathJobs`, `path_to_schedule_sound`: decoding every directed `s - t_l` walk into a
  valid permutation schedule `S` with `totalColorChange S = l + 2` and `totalTempChange S` equal
  to the walk weight.

For the `O(kHat * N^2)` edge-count bound and constructive DAG shortest-path solver
`shortestPathDAG`, see `Papers/arxiv_2507_20611/ShortestPathDAG.lean`.

## Source correspondence

- `algorithm.tex`: `sortedColorJobs`, `ScheduleGraphVertex`,
  `ScheduleGraphEdge`, `scheduleEdgeWeight`, `scheduleGraphVertex_card_le`,
  `scheduleGraph_isConservativeWeight`, `path_to_schedule_sound`.

## Formalization Notes

See `Papers/arxiv_2507_20611/Algorithm.lean` (`section4_errata_counterexample`) and
`README.md#formalization-notes` for the Section 4 indexing and transition-weight discrepancies
(`algorithm.tex` lines 30 and 42).
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List Quiver

/-! ### Temperature-Sorted Monochromatic Job Chains -/

/-- The subset of jobs in `P` having color `c : Bool`. -/
noncomputable def colorJobs (P : Finset (Job Bool)) (c : Bool) : Finset (Job Bool) := by
  classical exact P.filter (fun p ↦ p.color = c)

/-- The jobs of color `c : Bool` sorted in strictly increasing order of process temperature,
`p_1^c, ..., p_{N_c}^c` (`algorithm.tex`, line 3). -/
noncomputable def sortedColorJobs (P : Finset (Job Bool)) (c : Bool) : List (Job Bool) :=
  sortBlockAsc (colorJobs P c).toList

theorem sortedColorJobs_perm_toList (P : Finset (Job Bool)) (c : Bool) :
    (sortedColorJobs P c).Perm (colorJobs P c).toList :=
  sortBlockAsc_perm _

theorem mem_sortedColorJobs {P : Finset (Job Bool)} {c : Bool} {p : Job Bool} :
    p ∈ sortedColorJobs P c ↔ p ∈ P ∧ p.color = c := by
  classical
  rw [(sortedColorJobs_perm_toList P c).mem_iff, Finset.mem_toList]
  simp [colorJobs]

theorem sortedColorJobs_nodup (P : Finset (Job Bool)) (c : Bool) :
    (sortedColorJobs P c).Nodup :=
  (sortedColorJobs_perm_toList P c).nodup_iff.mpr (Finset.nodup_toList _)

theorem sortedColorJobs_pairwise_lt (P : Finset (Job Bool)) (c : Bool) :
    IsInternallySortedInc (sortedColorJobs P c) := by
  apply isInternallySortedInc_sortBlockAsc
  have hnd := (Finset.nodup_toList (colorJobs P c)).pairwise_of_forall_ne (fun x _ y _ hxy ↦ hxy)
  refine hnd.imp_of_mem (fun {x y} hx hy hne ht ↦ hne ?_)
  rw [Finset.mem_toList] at hx hy
  have hcx : x.color = c := by classical exact (Finset.mem_filter.mp hx).2
  have hcy : y.color = c := by classical exact (Finset.mem_filter.mp hy).2
  simp only [job_temp_apply] at ht
  simp only [job_color_apply] at hcx hcy
  ext
  · exact ht
  · exact hcx.trans hcy.symm

theorem sortedColorJobs_color {P : Finset (Job Bool)} {c : Bool} {p : Job Bool}
    (hp : p ∈ sortedColorJobs P c) : p.color = c :=
  (mem_sortedColorJobs.mp hp).2

theorem sortedColorJobs_perm_filter (P : Finset (Job Bool)) (c : Bool) :
    (sortedColorJobs P c).Perm (P.toList.filter (fun p ↦ p.color = c)) := by
  refine (perm_ext_iff_of_nodup (sortedColorJobs_nodup P c)
    ((Finset.nodup_toList P).filter _)).mpr ?_
  intro p
  simp [mem_sortedColorJobs, Finset.mem_toList]

theorem sortedColorJobs_append_perm (P : Finset (Job Bool)) :
    (sortedColorJobs P false ++ sortedColorJobs P true).Perm P.toList := by
  refine (Perm.append (sortedColorJobs_perm_filter P false)
    (sortedColorJobs_perm_filter P true)).trans ?_
  have hpart := List.filter_append_perm (fun p : Job Bool ↦ !p.color) P.toList
  have hf : P.toList.filter (fun p : Job Bool ↦ !p.color) =
      P.toList.filter (fun p : Job Bool ↦ p.color = false) := by
    congr 1
  have ht : P.toList.filter (fun p : Job Bool ↦ !(!p.color)) =
      P.toList.filter (fun p : Job Bool ↦ p.color = true) := by
    congr 1; ext p; cases p.color <;> rfl
  rw [hf, ht] at hpart
  exact hpart

theorem sortedColorJobs_getElem_lt {P : Finset (Job Bool)} {c : Bool} {i j : ℕ}
    (hj : j < (sortedColorJobs P c).length) (hij : i < j) :
    (sortedColorJobs P c)[i].temp < (sortedColorJobs P c)[j].temp :=
  (List.pairwise_iff_getElem.mp (isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)))
    i j (by omega) hj hij

theorem sortedColorJobs_getElem_le {P : Finset (Job Bool)} {c : Bool} {i j : ℕ}
    (hj : j < (sortedColorJobs P c).length) (hij : i ≤ j) :
    (sortedColorJobs P c)[i].temp ≤ (sortedColorJobs P c)[j].temp := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (sortedColorJobs_getElem_lt hj hlt).le

theorem sortedColorJobs_take_minTemp {P : Finset (Job Bool)} {c : Bool} {i : ℕ}
    (hi : i < (sortedColorJobs P c).length) :
    blockMinTemp ((sortedColorJobs P c).take (i + 1)) = (sortedColorJobs P c)[0].temp := by
  have hne : (sortedColorJobs P c).take (i + 1) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [List.length_take_of_le (by omega)] at hlen
    simp at hlen
  have hinc : IsInternallySortedInc ((sortedColorJobs P c).take (i + 1)) :=
    isInternallySortedInc_iff.mpr
      ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).take)
  rw [← hinc.head_temp_eq hne, List.head_eq_getElem]
  simp

theorem sortedColorJobs_take_maxTemp {P : Finset (Job Bool)} {c : Bool} {i : ℕ}
    (hi : i < (sortedColorJobs P c).length) :
    blockMaxTemp ((sortedColorJobs P c).take (i + 1)) = (sortedColorJobs P c)[i].temp := by
  have hne : (sortedColorJobs P c).take (i + 1) ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [List.length_take_of_le (by omega)] at hlen
    simp at hlen
  have hinc : IsInternallySortedInc ((sortedColorJobs P c).take (i + 1)) :=
    isInternallySortedInc_iff.mpr
      ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).take)
  rw [← hinc.getLast_temp_eq hne]
  have hlen : ((sortedColorJobs P c).take (i + 1)).length = i + 1 :=
    List.length_take_of_le (by omega)
  simp [List.getLast_eq_getElem, hlen]

theorem sortedColorJobs_drop_minTemp {P : Finset (Job Bool)} {c : Bool} {i : ℕ}
    (hi : i < (sortedColorJobs P c).length) :
    blockMinTemp ((sortedColorJobs P c).drop i) = (sortedColorJobs P c)[i].temp := by
  have hne : (sortedColorJobs P c).drop i ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hinc : IsInternallySortedInc ((sortedColorJobs P c).drop i) :=
    isInternallySortedInc_iff.mpr
      ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).drop)
  rw [← hinc.head_temp_eq hne]
  simp

theorem sortedColorJobs_drop_maxTemp {P : Finset (Job Bool)} {c : Bool} {i : ℕ}
    (hi : i < (sortedColorJobs P c).length) :
    blockMaxTemp ((sortedColorJobs P c).drop i) =
      (sortedColorJobs P c)[(sortedColorJobs P c).length - 1].temp := by
  have hne : (sortedColorJobs P c).drop i ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hinc : IsInternallySortedInc ((sortedColorJobs P c).drop i) :=
    isInternallySortedInc_iff.mpr
      ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).drop)
  rw [← hinc.getLast_temp_eq hne]
  have hlen : ((sortedColorJobs P c).drop i).length = (sortedColorJobs P c).length - i :=
    List.length_drop
  simp only [List.getLast_eq_getElem, hlen, List.getElem_drop]
  congr 2; omega

/-! ### Layered Shortest-Path Graph -/

/-- Vertices of the layered shortest-path graph (`algorithm.tex`, lines 5–20):
- `source`: start node `s`;
- `whiteEntry i`, `blackEntry j`: layer-0 entry nodes for the initial block;
- `card l c i j`: node `(i, j)` on the white (`c = false`) or black (`c = true`) card of layer
  `l ∈ {0, ..., kHat - 2}` (representing layer `l + 1 ∈ {1, ..., kHat - 1}`);
- `whiteExit l i`, `blackExit l j`: exit-graph nodes of layer `l` for the final block;
- `layerSink l`: layer sink `t_{l+1}`;
- `target`: global target node `t`. -/
inductive ScheduleGraphVertex (N₀ N₁ kHat : ℕ) : Type
  | source : ScheduleGraphVertex N₀ N₁ kHat
  | whiteEntry (i : Fin N₀) : ScheduleGraphVertex N₀ N₁ kHat
  | blackEntry (j : Fin N₁) : ScheduleGraphVertex N₀ N₁ kHat
  | card (l : Fin (kHat - 1)) (c : Bool) (i : Fin N₀) (j : Fin N₁) :
      ScheduleGraphVertex N₀ N₁ kHat
  | whiteExit (l : Fin (kHat - 1)) (i : Fin N₀) : ScheduleGraphVertex N₀ N₁ kHat
  | blackExit (l : Fin (kHat - 1)) (j : Fin N₁) : ScheduleGraphVertex N₀ N₁ kHat
  | layerSink (l : Fin (kHat - 1)) : ScheduleGraphVertex N₀ N₁ kHat
  | target : ScheduleGraphVertex N₀ N₁ kHat
  deriving DecidableEq

/-- Sum-and-product encoding of `ScheduleGraphVertex N₀ N₁ kHat` used to derive `Fintype`. -/
def scheduleVertexEquiv (N₀ N₁ kHat : ℕ) :
    ScheduleGraphVertex N₀ N₁ kHat ≃
      Unit ⊕ Fin N₀ ⊕ Fin N₁ ⊕ (Fin (kHat - 1) × Bool × Fin N₀ × Fin N₁) ⊕
      (Fin (kHat - 1) × Fin N₀) ⊕ (Fin (kHat - 1) × Fin N₁) ⊕ Fin (kHat - 1) ⊕ Unit where
  toFun
    | .source => .inl ()
    | .whiteEntry i => .inr (.inl i)
    | .blackEntry j => .inr (.inr (.inl j))
    | .card l c i j => .inr (.inr (.inr (.inl (l, c, i, j))))
    | .whiteExit l i => .inr (.inr (.inr (.inr (.inl (l, i)))))
    | .blackExit l j => .inr (.inr (.inr (.inr (.inr (.inl (l, j))))))
    | .layerSink l => .inr (.inr (.inr (.inr (.inr (.inr (.inl l))))))
    | .target => .inr (.inr (.inr (.inr (.inr (.inr (.inr ()))))))
  invFun
    | .inl () => .source
    | .inr (.inl i) => .whiteEntry i
    | .inr (.inr (.inl j)) => .blackEntry j
    | .inr (.inr (.inr (.inl (l, c, i, j)))) => .card l c i j
    | .inr (.inr (.inr (.inr (.inl (l, i))))) => .whiteExit l i
    | .inr (.inr (.inr (.inr (.inr (.inl (l, j)))))) => .blackExit l j
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl l)))))) => .layerSink l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr ())))))) => .target
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | i | j | ⟨l, c, i, j⟩ | ⟨l, i⟩ | ⟨l, j⟩ | l | ⟨⟩ <;> rfl

instance (N₀ N₁ kHat : ℕ) : Fintype (ScheduleGraphVertex N₀ N₁ kHat) :=
  Fintype.ofEquiv _ (scheduleVertexEquiv N₀ N₁ kHat).symm

/-- Exact vertex count of the layered shortest-path graph. -/
theorem scheduleGraphVertex_card (N₀ N₁ kHat : ℕ) :
    Fintype.card (ScheduleGraphVertex N₀ N₁ kHat) =
      1 + N₀ + N₁ + (kHat - 1) * (2 * N₀ * N₁ + N₀ + N₁ + 1) + 1 := by
  rw [Fintype.card_congr (scheduleVertexEquiv N₀ N₁ kHat)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool]
  ring

/-- Polynomial `O(kHat * N^2)` upper bound on the number of vertices in the shortest-path graph. -/
theorem scheduleGraphVertex_card_le {N₀ N₁ N kHat : ℕ} (h0 : N₀ ≤ N) (h1 : N₁ ≤ N) :
    Fintype.card (ScheduleGraphVertex N₀ N₁ kHat) ≤
      (kHat + 1) * (2 * N ^ 2 + 2 * N + 2) := by
  rw [scheduleGraphVertex_card]
  have hsq : N₀ * N₁ ≤ N ^ 2 := by nlinarith
  have hinner : 2 * N₀ * N₁ + N₀ + N₁ + 1 ≤ 2 * N ^ 2 + 2 * N + 2 := by nlinarith
  have hmul : (kHat - 1) * (2 * N₀ * N₁ + N₀ + N₁ + 1) ≤
      kHat * (2 * N ^ 2 + 2 * N + 2) :=
    Nat.mul_le_mul (by omega) hinner
  nlinarith

/-- Directed edges of the layered shortest-path graph (`algorithm.tex`, lines 5–39):
- `whiteCardToBlackCard` advances `(i, j)` on the white card of layer `l` to `(i, j + 1)` on
  the black card of layer `l + 1` (starting the next black block at `p_{j+1}^1`);
- `blackCardToWhiteCard` advances `(i, j)` on the black card of layer `l` to `(i + 1, j)` on
  the white card of layer `l + 1` (starting the next white block at `p_{i+1}^0`). -/
inductive ScheduleGraphEdge (N₀ N₁ kHat : ℕ) :
    ScheduleGraphVertex N₀ N₁ kHat → ScheduleGraphVertex N₀ N₁ kHat → Type
  | sourceToWhite (h0 : 0 < N₀) :
      ScheduleGraphEdge N₀ N₁ kHat .source (.whiteEntry ⟨0, h0⟩)
  | sourceToBlack (h1 : 0 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat .source (.blackEntry ⟨0, h1⟩)
  | whiteEntryStep (i : ℕ) (hi : i + 1 < N₀) :
      ScheduleGraphEdge N₀ N₁ kHat (.whiteEntry ⟨i, by omega⟩) (.whiteEntry ⟨i + 1, hi⟩)
  | blackEntryStep (j : ℕ) (hj : j + 1 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat (.blackEntry ⟨j, by omega⟩) (.blackEntry ⟨j + 1, hj⟩)
  | whiteEntryToBlackCard (hk : 0 < kHat - 1) (i : Fin N₀) (h1 : 0 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat (.whiteEntry i) (.card ⟨0, hk⟩ true i ⟨0, h1⟩)
  | blackEntryToWhiteCard (hk : 0 < kHat - 1) (j : Fin N₁) (h0 : 0 < N₀) :
      ScheduleGraphEdge N₀ N₁ kHat (.blackEntry j) (.card ⟨0, hk⟩ false ⟨0, h0⟩ j)
  | whiteCardStep (l : Fin (kHat - 1)) (i : ℕ) (hi : i + 1 < N₀) (j : Fin N₁) :
      ScheduleGraphEdge N₀ N₁ kHat (.card l false ⟨i, by omega⟩ j) (.card l false ⟨i + 1, hi⟩ j)
  | blackCardStep (l : Fin (kHat - 1)) (i : Fin N₀) (j : ℕ) (hj : j + 1 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat (.card l true i ⟨j, by omega⟩) (.card l true i ⟨j + 1, hj⟩)
  | whiteCardToBlackCard (l : ℕ) (hl : l + 1 < kHat - 1)
      (i : Fin N₀) (j : ℕ) (hj : j + 1 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat
        (.card ⟨l, by omega⟩ false i ⟨j, by omega⟩)
        (.card ⟨l + 1, hl⟩ true i ⟨j + 1, hj⟩)
  | blackCardToWhiteCard (l : ℕ) (hl : l + 1 < kHat - 1)
      (i : ℕ) (hi : i + 1 < N₀) (j : Fin N₁) :
      ScheduleGraphEdge N₀ N₁ kHat
        (.card ⟨l, by omega⟩ true ⟨i, by omega⟩ j)
        (.card ⟨l + 1, hl⟩ false ⟨i + 1, hi⟩ j)
  | blackCardToWhiteExit (l : Fin (kHat - 1)) (i : ℕ) (hi : i + 1 < N₀) (h1 : 0 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat
        (.card l true ⟨i, by omega⟩ ⟨N₁ - 1, Nat.sub_lt h1 Nat.one_pos⟩)
        (.whiteExit l ⟨i + 1, hi⟩)
  | whiteCardToBlackExit (l : Fin (kHat - 1)) (h0 : 0 < N₀) (j : ℕ) (hj : j + 1 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat
        (.card l false ⟨N₀ - 1, Nat.sub_lt h0 Nat.one_pos⟩ ⟨j, by omega⟩)
        (.blackExit l ⟨j + 1, hj⟩)
  | whiteExitStep (l : Fin (kHat - 1)) (i : ℕ) (hi : i + 1 < N₀) :
      ScheduleGraphEdge N₀ N₁ kHat (.whiteExit l ⟨i, by omega⟩) (.whiteExit l ⟨i + 1, hi⟩)
  | blackExitStep (l : Fin (kHat - 1)) (j : ℕ) (hj : j + 1 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat (.blackExit l ⟨j, by omega⟩) (.blackExit l ⟨j + 1, hj⟩)
  | whiteExitToSink (l : Fin (kHat - 1)) (h0 : 0 < N₀) :
      ScheduleGraphEdge N₀ N₁ kHat
        (.whiteExit l ⟨N₀ - 1, Nat.sub_lt h0 Nat.one_pos⟩) (.layerSink l)
  | blackExitToSink (l : Fin (kHat - 1)) (h1 : 0 < N₁) :
      ScheduleGraphEdge N₀ N₁ kHat
        (.blackExit l ⟨N₁ - 1, Nat.sub_lt h1 Nat.one_pos⟩) (.layerSink l)
  | layerSinkToTarget (l : Fin (kHat - 1)) :
      ScheduleGraphEdge N₀ N₁ kHat (.layerSink l) .target

instance (N₀ N₁ kHat : ℕ) : Quiver (ScheduleGraphVertex N₀ N₁ kHat) where
  Hom := ScheduleGraphEdge N₀ N₁ kHat

instance (N₀ N₁ kHat : ℕ) (u v : ScheduleGraphVertex N₀ N₁ kHat) :
    Subsingleton (u ⟶ v) where
  allEq e₁ e₂ := by cases e₁ <;> cases e₂ <;> rfl

/-- Nonnegative arc weights `c : (u ⟶ v) → ℝ` of the layered shortest-path graph. -/
noncomputable def scheduleEdgeWeight (P : Finset (Job Bool)) (kHat : ℕ) :
    ∀ {u v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat}, (u ⟶ v) → ℝ
  | _, _, .sourceToWhite _ => 0
  | _, _, .sourceToBlack _ => 0
  | _, _, .whiteEntryStep i hi =>
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp|
  | _, _, .blackEntryStep j hj =>
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp|
  | _, _, .whiteEntryToBlackCard _ i h1 =>
      have h0 : 0 < (sortedColorJobs P false).length := Nat.zero_lt_of_lt i.2
      min |(sortedColorJobs P true)[0].temp - (sortedColorJobs P false)[0].temp|
          |(sortedColorJobs P true)[0].temp - (sortedColorJobs P false)[i.1].temp|
  | _, _, .blackEntryToWhiteCard _ j h0 =>
      have h1 : 0 < (sortedColorJobs P true).length := Nat.zero_lt_of_lt j.2
      min |(sortedColorJobs P false)[0].temp - (sortedColorJobs P true)[0].temp|
          |(sortedColorJobs P false)[0].temp - (sortedColorJobs P true)[j.1].temp|
  | _, _, .whiteCardStep _ i hi _ =>
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp|
  | _, _, .blackCardStep _ _ j hj =>
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp|
  | _, _, .whiteCardToBlackCard _ _ i j hj =>
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P false)[i.1].temp|
  | _, _, .blackCardToWhiteCard _ _ i hi j =>
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P true)[j.1].temp|
  | _, _, .blackCardToWhiteExit _ i hi h1 =>
      min |(sortedColorJobs P false)[i + 1].temp -
            (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp|
          |(sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp -
            (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp|
  | _, _, .whiteCardToBlackExit _ h0 j hj =>
      min |(sortedColorJobs P true)[j + 1].temp -
            (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp|
          |(sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp -
            (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp|
  | _, _, .whiteExitStep _ i hi =>
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp|
  | _, _, .blackExitStep _ j hj =>
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp|
  | _, _, .whiteExitToSink _ _ => 0
  | _, _, .blackExitToSink _ _ => 0
  | _, _, .layerSinkToTarget _ => 0

@[simp] theorem scheduleEdgeWeight_sourceToWhite (P : Finset (Job Bool)) (kHat : ℕ)
    (h0 : 0 < (sortedColorJobs P false).length) :
    scheduleEdgeWeight P kHat (.sourceToWhite h0) = 0 := by rfl

@[simp] theorem scheduleEdgeWeight_sourceToBlack (P : Finset (Job Bool)) (kHat : ℕ)
    (h1 : 0 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.sourceToBlack h1) = 0 := by rfl

@[simp] theorem scheduleEdgeWeight_whiteEntryStep (P : Finset (Job Bool)) (kHat : ℕ)
    (i : ℕ) (hi : i + 1 < (sortedColorJobs P false).length) :
    scheduleEdgeWeight P kHat (.whiteEntryStep i hi) =
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_blackEntryStep (P : Finset (Job Bool)) (kHat : ℕ)
    (j : ℕ) (hj : j + 1 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.blackEntryStep j hj) =
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_whiteEntryToBlackCard (P : Finset (Job Bool)) (kHat : ℕ)
    (hk : 0 < kHat - 1) (i : Fin (sortedColorJobs P false).length)
    (h1 : 0 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.whiteEntryToBlackCard hk i h1) =
      have h0 : 0 < (sortedColorJobs P false).length := Nat.zero_lt_of_lt i.2
      min |(sortedColorJobs P true)[0].temp - (sortedColorJobs P false)[0].temp|
          |(sortedColorJobs P true)[0].temp - (sortedColorJobs P false)[i.1].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_blackEntryToWhiteCard (P : Finset (Job Bool)) (kHat : ℕ)
    (hk : 0 < kHat - 1) (j : Fin (sortedColorJobs P true).length)
    (h0 : 0 < (sortedColorJobs P false).length) :
    scheduleEdgeWeight P kHat (.blackEntryToWhiteCard hk j h0) =
      have h1 : 0 < (sortedColorJobs P true).length := Nat.zero_lt_of_lt j.2
      min |(sortedColorJobs P false)[0].temp - (sortedColorJobs P true)[0].temp|
          |(sortedColorJobs P false)[0].temp - (sortedColorJobs P true)[j.1].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_whiteCardStep (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (i : ℕ) (hi : i + 1 < (sortedColorJobs P false).length)
    (j : Fin (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.whiteCardStep l i hi j) =
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_blackCardStep (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (i : Fin (sortedColorJobs P false).length)
    (j : ℕ) (hj : j + 1 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.blackCardStep l i j hj) =
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_whiteCardToBlackCard (P : Finset (Job Bool)) (kHat : ℕ)
    (l : ℕ) (hl : l + 1 < kHat - 1)
    (i : Fin (sortedColorJobs P false).length) (j : ℕ)
    (hj : j + 1 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.whiteCardToBlackCard l hl i j hj) =
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P false)[i.1].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_blackCardToWhiteCard (P : Finset (Job Bool)) (kHat : ℕ)
    (l : ℕ) (hl : l + 1 < kHat - 1)
    (i : ℕ) (hi : i + 1 < (sortedColorJobs P false).length)
    (j : Fin (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.blackCardToWhiteCard l hl i hi j) =
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P true)[j.1].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_blackCardToWhiteExit (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (i : ℕ) (hi : i + 1 < (sortedColorJobs P false).length)
    (h1 : 0 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.blackCardToWhiteExit l i hi h1) =
      min |(sortedColorJobs P false)[i + 1].temp -
            (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp|
          |(sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp -
            (sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_whiteCardToBlackExit (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (h0 : 0 < (sortedColorJobs P false).length)
    (j : ℕ) (hj : j + 1 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.whiteCardToBlackExit l h0 j hj) =
      min |(sortedColorJobs P true)[j + 1].temp -
            (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp|
          |(sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp -
            (sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_whiteExitStep (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (i : ℕ) (hi : i + 1 < (sortedColorJobs P false).length) :
    scheduleEdgeWeight P kHat (.whiteExitStep l i hi) =
      |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_blackExitStep (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (j : ℕ) (hj : j + 1 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.blackExitStep l j hj) =
      |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp| := by rfl

@[simp] theorem scheduleEdgeWeight_whiteExitToSink (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (h0 : 0 < (sortedColorJobs P false).length) :
    scheduleEdgeWeight P kHat (.whiteExitToSink l h0) = 0 := by rfl

@[simp] theorem scheduleEdgeWeight_blackExitToSink (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) (h1 : 0 < (sortedColorJobs P true).length) :
    scheduleEdgeWeight P kHat (.blackExitToSink l h1) = 0 := by rfl

@[simp] theorem scheduleEdgeWeight_layerSinkToTarget (P : Finset (Job Bool)) (kHat : ℕ)
    (l : Fin (kHat - 1)) :
    scheduleEdgeWeight P kHat (.layerSinkToTarget l) = 0 := by rfl

theorem scheduleEdgeWeight_nonneg (P : Finset (Job Bool)) (kHat : ℕ)
    {u v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat} (e : u ⟶ v) :
    0 ≤ scheduleEdgeWeight P kHat e := by
  cases e <;> simp only [scheduleEdgeWeight, le_refl, abs_nonneg, le_min_iff, and_self]

/-- Because every arc weight in `scheduleEdgeWeight P kHat` is nonnegative, the weight function
is conservative (`Quiver.IsConservativeWeight`), ensuring well-defined finite shortest-path
distances (`Quiver.shortestPathDist`) without negative cycles. -/
theorem scheduleGraph_isConservativeWeight (P : Finset (Job Bool)) (kHat : ℕ) :
    Quiver.IsConservativeWeight (scheduleEdgeWeight P kHat) :=
  Quiver.isConservativeWeight_of_nonneg (fun _ _ e ↦ scheduleEdgeWeight_nonneg P kHat e)

/-! ### Path-to-Schedule Decoding and Forward Soundness -/

/-- Incremental job list emitted along each edge `e : u ⟶ v` of the shortest-path graph. -/
noncomputable def edgeJobs (P : Finset (Job Bool)) (kHat : ℕ) :
    ∀ {u v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat}, (u ⟶ v) → List (Job Bool)
  | _, _, .sourceToWhite _ => []
  | _, _, .sourceToBlack _ => []
  | _, _, .whiteEntryStep _ _ => []
  | _, _, .blackEntryStep _ _ => []
  | _, _, .whiteEntryToBlackCard _ i h1 =>
      orientFirstBlock ((sortedColorJobs P false).take (i.1 + 1)) (sortedColorJobs P true)[0] ++
        [(sortedColorJobs P true)[0]]
  | _, _, .blackEntryToWhiteCard _ j h0 =>
      orientFirstBlock ((sortedColorJobs P true).take (j.1 + 1)) (sortedColorJobs P false)[0] ++
        [(sortedColorJobs P false)[0]]
  | _, _, .whiteCardStep _ i hi _ => [(sortedColorJobs P false)[i + 1]]
  | _, _, .blackCardStep _ _ j hj => [(sortedColorJobs P true)[j + 1]]
  | _, _, .whiteCardToBlackCard _ _ _ j hj => [(sortedColorJobs P true)[j + 1]]
  | _, _, .blackCardToWhiteCard _ _ i hi _ => [(sortedColorJobs P false)[i + 1]]
  | _, _, .blackCardToWhiteExit _ i hi h1 =>
      orientLastBlock ((sortedColorJobs P false).drop (i + 1))
        (sortedColorJobs P true)[(sortedColorJobs P true).length - 1]
  | _, _, .whiteCardToBlackExit _ h0 j hj =>
      orientLastBlock ((sortedColorJobs P true).drop (j + 1))
        (sortedColorJobs P false)[(sortedColorJobs P false).length - 1]
  | _, _, .whiteExitStep _ _ _ => []
  | _, _, .blackExitStep _ _ _ => []
  | _, _, .whiteExitToSink _ _ => []
  | _, _, .blackExitToSink _ _ => []
  | _, _, .layerSinkToTarget _ => []

/-- Schedule decoded from any directed walk `p : Quiver.Path u v` in the layered graph. -/
noncomputable def pathJobs (P : Finset (Job Bool)) (kHat : ℕ) :
    ∀ {u v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat}, Quiver.Path u v → List (Job Bool)
  | _, _, .nil => []
  | _, _, .cons p e => pathJobs P kHat p ++ edgeJobs P kHat e

/-- Prefix invariant maintained along every walk `p : Quiver.Path .source v`. -/
def PrefixPathInvariant (P : Finset (Job Bool)) (kHat : ℕ) :
    ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat → List (Job Bool) → ℝ → Prop
  | .source, L, w => L = [] ∧ w = 0
  | .whiteEntry i, L, w =>
      have h0 : 0 < (sortedColorJobs P false).length := Nat.zero_lt_of_lt i.2
      L = [] ∧ w = (sortedColorJobs P false)[i.1].temp - (sortedColorJobs P false)[0].temp
  | .blackEntry j, L, w =>
      have h1 : 0 < (sortedColorJobs P true).length := Nat.zero_lt_of_lt j.2
      L = [] ∧ w = (sortedColorJobs P true)[j.1].temp - (sortedColorJobs P true)[0].temp
  | .card r c i j, L, w =>
      ∃ (hne : L ≠ []),
        L.getLast hne =
          (if c then (sortedColorJobs P true)[j.1] else (sortedColorJobs P false)[i.1]) ∧
        L.Perm ((sortedColorJobs P false).take (i.1 + 1) ++
          (sortedColorJobs P true).take (j.1 + 1)) ∧
        totalColorChange L = r.1 + 1 ∧
        totalTempChange L = w
  | .whiteExit r i, L, w =>
      have h0 : 0 < (sortedColorJobs P false).length := Nat.zero_lt_of_lt i.2
      IsSchedule P L ∧
      totalColorChange L = r.1 + 2 ∧
      w = totalTempChange L -
        ((sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp -
          (sortedColorJobs P false)[i.1].temp)
  | .blackExit r j, L, w =>
      have h1 : 0 < (sortedColorJobs P true).length := Nat.zero_lt_of_lt j.2
      IsSchedule P L ∧
      totalColorChange L = r.1 + 2 ∧
      w = totalTempChange L -
        ((sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp -
          (sortedColorJobs P true)[j.1].temp)
  | .layerSink r, L, w =>
      IsSchedule P L ∧ totalColorChange L = r.1 + 2 ∧ totalTempChange L = w
  | .target, L, w =>
      ∃ r : Fin (kHat - 1), IsSchedule P L ∧ totalColorChange L = r.1 + 2 ∧ totalTempChange L = w

private lemma totalColorChange_eq_zero_of_monochromatic {c : Bool} :
    ∀ {L : List (Job Bool)}, (∀ q ∈ L, q.color = c) → totalColorChange L = 0
  | [], _ => totalColorChange_nil
  | [_], _ => totalColorChange_singleton _
  | a :: b :: rest, h => by
    rw [totalColorChange_cons_cons,
      ite_eq_left_iff.mpr (fun hne ↦ absurd ((h a mem_cons_self).trans
        (h b (mem_cons_of_mem a mem_cons_self)).symm) hne),
      zero_add]
    exact totalColorChange_eq_zero_of_monochromatic (fun q hq ↦ h q (mem_cons_of_mem a hq))

private lemma take_one_eq_getElem_zero {α : Type*} (L : List α) (h : 0 < L.length) :
    L.take 1 = [L[0]] := by
  cases L with
  | nil => simp at h
  | cons a as => rfl

private lemma take_add_one_eq_append {α : Type*} (L : List α) (n : ℕ) (hn : n < L.length) :
    L.take (n + 1) = L.take n ++ [L[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]

private lemma pairwise_temp_ne_take {P : Finset (Job Bool)} {c : Bool} (n : ℕ) :
    ((sortedColorJobs P c).take n).Pairwise (fun a b ↦ a.temp ≠ b.temp) :=
  ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).take).imp
    (fun h ↦ ne_of_lt h)

private lemma pairwise_temp_ne_drop {P : Finset (Job Bool)} {c : Bool} (n : ℕ) :
    ((sortedColorJobs P c).drop n).Pairwise (fun a b ↦ a.temp ≠ b.temp) :=
  ((isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).drop).imp
    (fun h ↦ ne_of_lt h)

theorem prefixPathInvariant_of_path {P : Finset (Job Bool)} {kHat : ℕ}
    {v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kHat}
    (p : Quiver.Path .source v) :
    PrefixPathInvariant P kHat v (pathJobs P kHat p) (p.addWeight (scheduleEdgeWeight P kHat)) := by
  induction p with
  | nil => simp [PrefixPathInvariant, pathJobs, Path.addWeight_nil]
  | @cons u v p e ih =>
    cases e with
    | sourceToWhite h0 =>
      rcases ih with ⟨hL, hw⟩
      simp [PrefixPathInvariant, pathJobs, edgeJobs, Path.addWeight_cons, scheduleEdgeWeight,
        hL, hw]
    | sourceToBlack h1 =>
      rcases ih with ⟨hL, hw⟩
      simp [PrefixPathInvariant, pathJobs, edgeJobs, Path.addWeight_cons, scheduleEdgeWeight,
        hL, hw]
    | whiteEntryStep i hi =>
      rcases ih with ⟨hL, hw⟩
      have hlt : (sortedColorJobs P false)[i].temp ≤ (sortedColorJobs P false)[i + 1].temp :=
        sortedColorJobs_getElem_le hi (Nat.le_succ i)
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, hL, hw, abs_of_nonneg (sub_nonneg.mpr hlt)]
      exact ⟨trivial, by ring⟩
    | blackEntryStep j hj =>
      rcases ih with ⟨hL, hw⟩
      have hlt : (sortedColorJobs P true)[j].temp ≤ (sortedColorJobs P true)[j + 1].temp :=
        sortedColorJobs_getElem_le hj (Nat.le_succ j)
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, hL, hw, abs_of_nonneg (sub_nonneg.mpr hlt)]
      exact ⟨trivial, by ring⟩
    | whiteEntryToBlackCard hk i h1 =>
      rcases ih with ⟨hL, hw⟩
      have hi_lt := i.2
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, hL, nil_append]
      have hT₀_ne : (sortedColorJobs P false).take (i.1 + 1) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        rw [List.length_take_of_le (by omega)] at hlen
        simp at hlen
      obtain ⟨hB₀_ne, hB₀_perm, _, hB₀_temp, hB₀_junc⟩ :=
        firstBlock_best_orientation_cost hT₀_ne (pairwise_temp_ne_take (i.1 + 1))
          (sortedColorJobs P true)[0]
      set B₀ := orientFirstBlock ((sortedColorJobs P false).take (i.1 + 1))
        (sortedColorJobs P true)[0]
      have hne' : (B₀ ++ [(sortedColorJobs P true)[0]]) ≠ [] :=
        append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
      refine ⟨hne', by simp, ?_, ?_, ?_⟩
      · rw [take_one_eq_getElem_zero (sortedColorJobs P true) h1]
        exact hB₀_perm.append_right [(sortedColorJobs P true)[0]]
      · rw [totalColorChange_append, totalColorChange_singleton, add_zero]
        have hB₀_col0 : totalColorChange B₀ = 0 :=
          totalColorChange_eq_zero_of_monochromatic
            (fun q hq ↦ sortedColorJobs_color (List.mem_of_mem_take (hB₀_perm.mem_iff.mp hq)))
        have hcol_ne : (B₀.getLast hB₀_ne).color ≠ (sortedColorJobs P true)[0].color := by
          have h1c := sortedColorJobs_color
            (List.mem_of_mem_take (hB₀_perm.mem_iff.mp (List.getLast_mem hB₀_ne)))
          have h2c : (sortedColorJobs P true)[0].color = true :=
            sortedColorJobs_color (List.getElem_mem h1)
          rw [h1c, h2c]; decide
        rw [hB₀_col0, zero_add, colorJunctionCost_eq_of_ne_nil hB₀_ne (cons_ne_nil _ _),
          List.head_cons, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcol_ne)]
      · rw [Path.addWeight_cons, hw, scheduleEdgeWeight,
          totalTempChange_append, totalTempChange_singleton, add_zero,
          tempJunctionCost_eq_of_ne_nil hB₀_ne (cons_ne_nil _ _), List.head_cons,
          hB₀_temp, hB₀_junc, sortedColorJobs_take_maxTemp i.2, sortedColorJobs_take_minTemp i.2,
          min_comm]
    | blackEntryToWhiteCard hk j h0 =>
      rcases ih with ⟨hL, hw⟩
      have hj_lt := j.2
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, hL, nil_append]
      have hT₁_ne : (sortedColorJobs P true).take (j.1 + 1) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        rw [List.length_take_of_le (by omega)] at hlen
        simp at hlen
      obtain ⟨hB₀_ne, hB₀_perm, _, hB₀_temp, hB₀_junc⟩ :=
        firstBlock_best_orientation_cost hT₁_ne (pairwise_temp_ne_take (j.1 + 1))
          (sortedColorJobs P false)[0]
      set B₀ := orientFirstBlock ((sortedColorJobs P true).take (j.1 + 1))
        (sortedColorJobs P false)[0]
      have hne' : (B₀ ++ [(sortedColorJobs P false)[0]]) ≠ [] :=
        append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
      refine ⟨hne', by simp, ?_, ?_, ?_⟩
      · rw [take_one_eq_getElem_zero (sortedColorJobs P false) h0]
        exact (hB₀_perm.append_right [(sortedColorJobs P false)[0]]).trans
          List.perm_append_comm
      · rw [totalColorChange_append, totalColorChange_singleton, add_zero]
        have hB₀_col0 : totalColorChange B₀ = 0 :=
          totalColorChange_eq_zero_of_monochromatic
            (fun q hq ↦ sortedColorJobs_color (List.mem_of_mem_take (hB₀_perm.mem_iff.mp hq)))
        have hcol_ne : (B₀.getLast hB₀_ne).color ≠ (sortedColorJobs P false)[0].color := by
          have h1c := sortedColorJobs_color
            (List.mem_of_mem_take (hB₀_perm.mem_iff.mp (List.getLast_mem hB₀_ne)))
          have h2c : (sortedColorJobs P false)[0].color = false :=
            sortedColorJobs_color (List.getElem_mem h0)
          rw [h1c, h2c]; decide
        rw [hB₀_col0, zero_add, colorJunctionCost_eq_of_ne_nil hB₀_ne (cons_ne_nil _ _),
          List.head_cons, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcol_ne)]
      · rw [Path.addWeight_cons, hw, scheduleEdgeWeight,
          totalTempChange_append, totalTempChange_singleton, add_zero,
          tempJunctionCost_eq_of_ne_nil hB₀_ne (cons_ne_nil _ _), List.head_cons,
          hB₀_temp, hB₀_junc, sortedColorJobs_take_maxTemp j.2, sortedColorJobs_take_minTemp j.2,
          min_comm]
    | whiteCardStep l i hi j =>
      rcases ih with ⟨hne, hlast, hperm, hcol, htemp⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      dsimp only at hperm
      simp only [PrefixPathInvariant, pathJobs, edgeJobs]
      have htake := take_add_one_eq_append (sortedColorJobs P false) (i + 1) hi
      set L := pathJobs P kHat p
      set x := (sortedColorJobs P false)[i + 1]
      have hne' : (L ++ [x]) ≠ [] := append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
      refine ⟨hne', by simp, ?_, ?_, ?_⟩
      · refine (hperm.append_right [x]).trans ?_
        rw [htake]
        simp only [append_assoc]
        exact (Perm.refl _).append List.perm_append_comm
      · rw [totalColorChange_append, totalColorChange_singleton, add_zero,
          colorJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _), List.head_cons, hlast]
        have hc1 : (sortedColorJobs P false)[i].color = false :=
          sortedColorJobs_color (List.getElem_mem (by omega))
        have hc2 : x.color = false := sortedColorJobs_color (List.getElem_mem hi)
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (hc1.trans hc2.symm) hne), add_zero, hcol]
      · rw [Path.addWeight_cons, scheduleEdgeWeight, totalTempChange_append,
          totalTempChange_singleton, add_zero, tempJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _),
          List.head_cons, hlast, htemp]
    | blackCardStep l i j hj =>
      rcases ih with ⟨hne, hlast, hperm, hcol, htemp⟩
      simp only [↓reduceIte] at hlast
      dsimp only at hperm
      simp only [PrefixPathInvariant, pathJobs, edgeJobs]
      have htake := take_add_one_eq_append (sortedColorJobs P true) (j + 1) hj
      set L := pathJobs P kHat p
      set y := (sortedColorJobs P true)[j + 1]
      have hne' : (L ++ [y]) ≠ [] := append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
      refine ⟨hne', by simp, ?_, ?_, ?_⟩
      · rw [htake, ← append_assoc]
        exact hperm.append_right [y]
      · rw [totalColorChange_append, totalColorChange_singleton, add_zero,
          colorJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _), List.head_cons, hlast]
        have hc1 : (sortedColorJobs P true)[j].color = true :=
          sortedColorJobs_color (List.getElem_mem (by omega))
        have hc2 : y.color = true := sortedColorJobs_color (List.getElem_mem hj)
        rw [ite_eq_left_iff.mpr (fun hne ↦ absurd (hc1.trans hc2.symm) hne), add_zero, hcol]
      · rw [Path.addWeight_cons, scheduleEdgeWeight, totalTempChange_append,
          totalTempChange_singleton, add_zero, tempJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _),
          List.head_cons, hlast, htemp]
    | whiteCardToBlackCard l hl i j hj =>
      rcases ih with ⟨hne, hlast, hperm, hcol, htemp⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      dsimp only at hperm
      simp only [PrefixPathInvariant, pathJobs, edgeJobs]
      have htake := take_add_one_eq_append (sortedColorJobs P true) (j + 1) hj
      set L := pathJobs P kHat p
      set y := (sortedColorJobs P true)[j + 1]
      have hne' : (L ++ [y]) ≠ [] := append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
      refine ⟨hne', by simp, ?_, ?_, ?_⟩
      · rw [htake, ← append_assoc]
        exact hperm.append_right [y]
      · rw [totalColorChange_append, totalColorChange_singleton, add_zero,
          colorJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _), List.head_cons, hlast]
        have hc1 : (sortedColorJobs P false)[i.1].color = false :=
          sortedColorJobs_color (List.getElem_mem i.2)
        have hc2 : y.color = true := sortedColorJobs_color (List.getElem_mem hj)
        rw [ite_eq_right_iff.mpr (fun heq ↦ by rw [hc1, hc2] at heq; cases heq), hcol]
      · rw [Path.addWeight_cons, scheduleEdgeWeight, totalTempChange_append,
          totalTempChange_singleton, add_zero, tempJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _),
          List.head_cons, hlast, htemp]
    | blackCardToWhiteCard l hl i hi j =>
      rcases ih with ⟨hne, hlast, hperm, hcol, htemp⟩
      simp only [↓reduceIte] at hlast
      dsimp only at hperm
      simp only [PrefixPathInvariant, pathJobs, edgeJobs]
      have htake := take_add_one_eq_append (sortedColorJobs P false) (i + 1) hi
      set L := pathJobs P kHat p
      set x := (sortedColorJobs P false)[i + 1]
      have hne' : (L ++ [x]) ≠ [] := append_ne_nil_of_right_ne_nil _ (cons_ne_nil _ _)
      refine ⟨hne', by simp, ?_, ?_, ?_⟩
      · refine (hperm.append_right [x]).trans ?_
        rw [htake]
        simp only [append_assoc]
        exact (Perm.refl _).append List.perm_append_comm
      · rw [totalColorChange_append, totalColorChange_singleton, add_zero,
          colorJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _), List.head_cons, hlast]
        have hc1 : (sortedColorJobs P true)[j.1].color = true :=
          sortedColorJobs_color (List.getElem_mem j.2)
        have hc2 : x.color = false := sortedColorJobs_color (List.getElem_mem hi)
        rw [ite_eq_right_iff.mpr (fun heq ↦ by rw [hc1, hc2] at heq; cases heq), hcol]
      · rw [Path.addWeight_cons, scheduleEdgeWeight, totalTempChange_append,
          totalTempChange_singleton, add_zero, tempJunctionCost_eq_of_ne_nil hne (cons_ne_nil _ _),
          List.head_cons, hlast, htemp]
    | blackCardToWhiteExit l i hi h1 =>
      rcases ih with ⟨hne, hlast, hperm, hcol, htemp⟩
      simp only [↓reduceIte] at hlast
      simp only [PrefixPathInvariant, pathJobs, edgeJobs]
      set wJobs := sortedColorJobs P false
      set bJobs := sortedColorJobs P true
      set p_last := bJobs[bJobs.length - 1]
      set T_end := wJobs.drop (i + 1)
      have hT_end_ne : T_end ≠ [] := by
        intro h; have := congrArg List.length h; simp [T_end] at this; omega
      obtain ⟨hB_ne, hB_perm, _, hB_temp, hB_junc⟩ :=
        lastBlock_best_orientation_cost hT_end_ne (pairwise_temp_ne_drop (i + 1)) p_last
      set B_last := orientLastBlock T_end p_last
      have hsub1 : bJobs.length - 1 + 1 = bJobs.length := Nat.sub_add_cancel h1
      rw [hsub1, List.take_length] at hperm
      refine ⟨?_, ?_, ?_⟩
      · rw [isSchedule_def]
        have hp1 : (pathJobs P kHat p ++ B_last).Perm (wJobs ++ bJobs) := by
          have h1p : (pathJobs P kHat p ++ B_last).Perm
              ((wJobs.take (i + 1) ++ bJobs) ++ wJobs.drop (i + 1)) :=
            hperm.append hB_perm
          refine h1p.trans ?_
          have hsplit : wJobs = wJobs.take (i + 1) ++ wJobs.drop (i + 1) :=
            (List.take_append_drop (i + 1) wJobs).symm
          conv_rhs => rw [hsplit]
          simp only [append_assoc]
          exact Perm.append (Perm.refl _) List.perm_append_comm
        exact hp1.trans (sortedColorJobs_append_perm P)
      · rw [totalColorChange_append, colorJunctionCost_eq_of_ne_nil hne hB_ne, hlast]
        have hB_col0 : totalColorChange B_last = 0 :=
          totalColorChange_eq_zero_of_monochromatic
            (fun q hq ↦ sortedColorJobs_color (List.mem_of_mem_drop (hB_perm.mem_iff.mp hq)))
        have hcol_ne : p_last.color ≠ (B_last.head hB_ne).color := by
          have h1c : p_last.color = true := sortedColorJobs_color
            (List.getElem_mem (Nat.sub_lt h1 Nat.one_pos))
          have h2c := sortedColorJobs_color
            (List.mem_of_mem_drop (hB_perm.mem_iff.mp (List.head_mem hB_ne)))
          rw [h1c, h2c]; decide
        rw [hB_col0, add_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcol_ne), hcol]
      · rw [Path.addWeight_cons, scheduleEdgeWeight, totalTempChange_append,
          tempJunctionCost_eq_of_ne_nil hne hB_ne, hlast, htemp, hB_temp, hB_junc,
          sortedColorJobs_drop_minTemp hi, sortedColorJobs_drop_maxTemp hi]
        ring
    | whiteCardToBlackExit l h0 j hj =>
      rcases ih with ⟨hne, hlast, hperm, hcol, htemp⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      simp only [PrefixPathInvariant, pathJobs, edgeJobs]
      set wJobs := sortedColorJobs P false
      set bJobs := sortedColorJobs P true
      set p_last := wJobs[wJobs.length - 1]
      set T_end := bJobs.drop (j + 1)
      have hT_end_ne : T_end ≠ [] := by
        intro h; have := congrArg List.length h; simp [T_end] at this; omega
      obtain ⟨hB_ne, hB_perm, _, hB_temp, hB_junc⟩ :=
        lastBlock_best_orientation_cost hT_end_ne (pairwise_temp_ne_drop (j + 1)) p_last
      set B_last := orientLastBlock T_end p_last
      have hsub0 : wJobs.length - 1 + 1 = wJobs.length := Nat.sub_add_cancel h0
      rw [hsub0, List.take_length] at hperm
      refine ⟨?_, ?_, ?_⟩
      · rw [isSchedule_def]
        have hp1 : (pathJobs P kHat p ++ B_last).Perm (wJobs ++ bJobs) := by
          have h1p : (pathJobs P kHat p ++ B_last).Perm
              ((wJobs ++ bJobs.take (j + 1)) ++ bJobs.drop (j + 1)) :=
            hperm.append hB_perm
          refine h1p.trans ?_
          rw [append_assoc, List.take_append_drop]
        exact hp1.trans (sortedColorJobs_append_perm P)
      · rw [totalColorChange_append, colorJunctionCost_eq_of_ne_nil hne hB_ne, hlast]
        have hB_col0 : totalColorChange B_last = 0 :=
          totalColorChange_eq_zero_of_monochromatic
            (fun q hq ↦ sortedColorJobs_color (List.mem_of_mem_drop (hB_perm.mem_iff.mp hq)))
        have hcol_ne : p_last.color ≠ (B_last.head hB_ne).color := by
          have h1c : p_last.color = false := sortedColorJobs_color
            (List.getElem_mem (Nat.sub_lt h0 Nat.one_pos))
          have h2c := sortedColorJobs_color
            (List.mem_of_mem_drop (hB_perm.mem_iff.mp (List.head_mem hB_ne)))
          rw [h1c, h2c]; decide
        rw [hB_col0, add_zero, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcol_ne), hcol]
      · rw [Path.addWeight_cons, scheduleEdgeWeight, totalTempChange_append,
          tempJunctionCost_eq_of_ne_nil hne hB_ne, hlast, htemp, hB_temp, hB_junc,
          sortedColorJobs_drop_minTemp hj, sortedColorJobs_drop_maxTemp hj]
        ring
    | whiteExitStep l i hi =>
      rcases ih with ⟨hsched, hcol, hw⟩
      have hlt : (sortedColorJobs P false)[i].temp ≤ (sortedColorJobs P false)[i + 1].temp :=
        sortedColorJobs_getElem_le hi (Nat.le_succ i)
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, abs_of_nonneg (sub_nonneg.mpr hlt)]
      refine ⟨hsched, hcol, ?_⟩
      rw [hw]; ring
    | blackExitStep l j hj =>
      rcases ih with ⟨hsched, hcol, hw⟩
      have hlt : (sortedColorJobs P true)[j].temp ≤ (sortedColorJobs P true)[j + 1].temp :=
        sortedColorJobs_getElem_le hj (Nat.le_succ j)
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, abs_of_nonneg (sub_nonneg.mpr hlt)]
      refine ⟨hsched, hcol, ?_⟩
      rw [hw]; ring
    | whiteExitToSink l h0 =>
      rcases ih with ⟨hsched, hcol, hw⟩
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, sub_self, sub_zero, add_zero] at hw ⊢
      exact ⟨hsched, hcol, hw.symm⟩
    | blackExitToSink l h1 =>
      rcases ih with ⟨hsched, hcol, hw⟩
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, sub_self, sub_zero, add_zero] at hw ⊢
      exact ⟨hsched, hcol, hw.symm⟩
    | layerSinkToTarget l =>
      rcases ih with ⟨hsched, hcol, htemp⟩
      simp only [PrefixPathInvariant, pathJobs, edgeJobs, append_nil, Path.addWeight_cons,
        scheduleEdgeWeight, add_zero]
      exact ⟨l, hsched, hcol, htemp⟩

/-- **Forward soundness of `s - t_l` paths** (`algorithm.tex`, line 42): every directed walk `p`
from `s` to `t_{l+1}` (`l : Fin (kHat - 1)`) decodes to a feasible schedule `pathJobs P kHat p`
with `l + 2 ≤ kHat` color changes (`l + 3` blocks) whose total temperature change equals the
walk weight `p.addWeight (scheduleEdgeWeight P kHat)`. -/
theorem path_to_schedule_sound {P : Finset (Job Bool)} {kHat : ℕ}
    {l : Fin (kHat - 1)} (p : Quiver.Path .source (.layerSink l)) :
    IsFeasibleSchedule P kHat (pathJobs P kHat p) ∧
      totalColorChange (pathJobs P kHat p) = l.1 + 2 ∧
      totalTempChange (pathJobs P kHat p) = p.addWeight (scheduleEdgeWeight P kHat) := by
  obtain ⟨hsched, hcol, htemp⟩ := prefixPathInvariant_of_path p
  have hl_bound : l.1 + 2 ≤ kHat := by have := l.2; omega
  exact ⟨isFeasibleSchedule_iff.mpr ⟨hsched, by omega⟩, hcol, htemp⟩

/-- **Forward soundness of `s - t` paths** (`algorithm.tex`, line 42): every directed walk `p`
from `s` to the global target `t` decodes to a feasible schedule `pathJobs P kHat p` with at most
`kHat` color changes whose total temperature change equals
`p.addWeight (scheduleEdgeWeight P kHat)`. -/
theorem target_path_to_schedule_sound {P : Finset (Job Bool)} {kHat : ℕ}
    (p : Quiver.Path .source .target) :
    IsFeasibleSchedule P kHat (pathJobs P kHat p) ∧
      totalTempChange (pathJobs P kHat p) = p.addWeight (scheduleEdgeWeight P kHat) := by
  obtain ⟨l, hsched, hcol, htemp⟩ := prefixPathInvariant_of_path p
  have hl_bound : l.1 + 2 ≤ kHat := by have := l.2; omega
  exact ⟨isFeasibleSchedule_iff.mpr ⟨hsched, by omega⟩, htemp⟩

attribute [nolint defsWithUnderscore]
  colorJobs
  sortedColorJobs
  instDecidableEqScheduleGraphVertex.decEq
  instDecidableEqScheduleGraphVertex
  scheduleVertexEquiv
  instFintypeScheduleGraphVertex
  instQuiverScheduleGraphVertex
  scheduleEdgeWeight
  edgeJobs
  pathJobs
  PrefixPathInvariant

end Papers.arxiv_2507_20611
