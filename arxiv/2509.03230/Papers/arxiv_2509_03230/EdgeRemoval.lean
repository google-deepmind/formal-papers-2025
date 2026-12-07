module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel, "Network
   connectivity analysis via shortest paths", arXiv:2509.03230 (v2),
   https://arxiv.org/abs/2509.03230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03230.Betweenness
public import PaperLib.Combinatorics.Digraph.RootedForest

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Removal, Braess-Type Connectivity Increase, and Girvan–Newman Algorithms

Formalization of Section 4.1, Section 4.2
(`\label{4.2}`, Algorithms 1 & 2), Remark 4, and Remark 5 of
Silvia Noschese and Lothar Reichel, *"Network connectivity analysis via shortest paths"*
(`arXiv:2509.03230v2`), using canonical `Digraph.deleteArc` on `Digraph V`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2509_03230

/-! ### Section 4.1: Edge Removal, Remark 3, Proposition 11, and Braess-Type Increases -/

section EdgeRemoval

variable {V : Type*}

/-- Deleting an arc from a loopless digraph leaves a loopless digraph. -/
theorem isLoopless_deleteArc {D : Digraph V} (hD : D.IsLoopless) (i j : V) :
    (D.deleteArc i j).IsLoopless := hD.anti (D.deleteArc_le i j)

/-- **Remark 3**: deleting an arc cannot decrease any $K$-path length entry. -/
theorem kPathLength_le_deleteArc (D : Digraph V) (K : ℕ) (i j u v : V) :
    kPathLength D K u v ≤ kPathLength (D.deleteArc i j) K u v := by
  have hed := Digraph.edist_anti (D.deleteArc_le i j) u v
  by_cases h2 : (D.deleteArc i j).edist u v ≤ (K : ℕ∞)
  · rw [kPathLength_of_le (hed.trans h2), kPathLength_of_le h2]; exact hed
  · rw [kPathLength_of_gt (lt_of_not_ge h2)]; exact le_top

/-- **Remark 3**: deleting an arc cannot decrease any path-length entry. -/
theorem pathLength_le_deleteArc [Fintype V] (D : Digraph V) (i j u v : V) :
    pathLength D u v ≤ pathLength (D.deleteArc i j) u v :=
  kPathLength_le_deleteArc D (Fintype.card V - 1) i j u v

/-- **Remark 3**: deleting an arc cannot increase global $K$-efficiency. -/
theorem globalKEfficiency_deleteArc_le [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i j : V) :
    globalKEfficiency (D.deleteArc i j) K ≤ globalKEfficiency D K :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
    invLength_anti_of_one_le (one_le_kPathLength_of_ne D K (Finset.ne_of_mem_erase hv).symm)
      (kPathLength_le_deleteArc D K i j u v)) (normFactor_nonneg V)

/-- **Remark 3**: deleting an arc cannot increase global efficiency. -/
theorem globalEfficiency_deleteArc_le [Fintype V] [DecidableEq V] (D : Digraph V) (i j : V) :
    globalEfficiency (D.deleteArc i j) ≤ globalEfficiency D :=
  globalKEfficiency_deleteArc_le D (Fintype.card V - 1) i j

/-- **Proposition 11**: in a loopless digraph `D`, deleting `(i, j)` strictly
increases $c^{(2)} - c^{(1)}$ iff
$c^{(2)}_{\mathcal{G}} - c^{(2)}_{\tilde{\mathcal{G}}} < 1 / (n (n - 1))$. -/
theorem prop_remij [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) {i j : V} (hadj : D.Adj i j) :
    let D' := D.deleteArc i j
    globalKConnectivity D' 2 - globalKConnectivity D' 1 >
        globalKConnectivity D 2 - globalKConnectivity D 1 ↔
      globalKConnectivity D 2 - globalKConnectivity D' 2 <
        1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  intro D'
  have hc1 := globalOneConnectivity_eq hD
  have hc1' := globalOneConnectivity_eq (isLoopless_deleteArc hD i j)
  have harc : (D'.arcCount : ℝ) + 1 = (D.arcCount : ℝ) := by
    exact_mod_cast D.arcCount_deleteArc_add_one hadj
  have hdiff1 : globalKConnectivity D 1 - globalKConnectivity D' 1 =
      1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [hc1, hc1', ← sub_div, ← harc]; ring
  constructor <;> intro h <;> linarith

/-- **Braess-type direct connectivity increase**: for `i ≠ j` with `D.Adj i j`,
if `pathLength (D.deleteArc i j) i j = l_tilde` and `1 < l_tilde < pathCounter`, then the `(i, j)`
connectivity term equals `1` in `D` and is strictly greater than `1` in `D.deleteArc i j`. -/
theorem braess_direct_connectivity_gt [Fintype V] {D : Digraph V}
    {i j : V} {l_tilde : ℕ} (hne : i ≠ j) (hadj : D.Adj i j)
    (hlen : pathLength (D.deleteArc i j) i j = (l_tilde : ℕ∞)) (hl1 : 1 < l_tilde)
    (hlc : l_tilde < pathCounter (D.deleteArc i j) i j) :
    (pathCounter D i j : ℝ) * invLength (pathLength D i j) = 1 ∧
      (1 : ℝ) < (pathCounter (D.deleteArc i j) i j : ℝ) *
        invLength (pathLength (D.deleteArc i j) i j) := by
  have hcard : 1 ≤ Fintype.card V - 1 := by
    have := Fintype.one_lt_card_iff.mpr ⟨i, j, hne⟩; omega
  obtain ⟨hl_orig, hc_orig⟩ := prop_fnnz_of_adj hne hadj hcard
  refine ⟨?_, ?_⟩
  · change (kPathCounter D (Fintype.card V - 1) i j : ℝ) *
        invLength (kPathLength D (Fintype.card V - 1) i j) = 1
    rw [hl_orig, hc_orig]; simp
  · rw [hlen, invLength_natCast, mul_one_div,
      one_lt_div (Nat.cast_pos.mpr (by omega : 0 < l_tilde))]
    exact_mod_cast hlc

/-- **Braess-type indirect connectivity increase** (multiplicative condition). -/
theorem braess_indirect_connectivity_gt_of_mul_gt [Fintype V] {D : Digraph V}
    {i j h k : V} {l_hk l_tilde : ℕ}
    (hlen_hk : pathLength D h k = (l_hk : ℕ∞)) (hl_hk : 1 ≤ l_hk) (hl_tilde : 1 ≤ l_tilde)
    (hlen_hk' : pathLength (D.deleteArc i j) h k = ((l_hk - 1 + l_tilde : ℕ) : ℕ∞))
    (hcnt_hk' : pathCounter (D.deleteArc i j) h k =
      pathCounter D h k * pathCounter (D.deleteArc i j) i j)
    (hmul : l_hk - 1 + l_tilde < pathCounter (D.deleteArc i j) i j * l_hk) :
    (pathCounter D h k : ℝ) * invLength (pathLength D h k) <
      (pathCounter (D.deleteArc i j) h k : ℝ) * invLength (pathLength (D.deleteArc i j) h k) := by
  have hed_ne_top : D.edist h k ≠ ⊤ := by
    rw [← pathLength_eq_edist, hlen_hk]; exact ENat.natCast_ne_top l_hk
  have hc_pos : (0 : ℝ) < (pathCounter D h k : ℝ) := by
    exact_mod_cast one_le_kPathCounter_of_le (edist_le_card_sub_one_of_ne_top hed_ne_top)
  rw [hlen_hk, hlen_hk', hcnt_hk', invLength_natCast, invLength_natCast, mul_one_div, mul_one_div,
    Nat.cast_mul, div_lt_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))]
  have hmulR : ((l_hk - 1 + l_tilde : ℕ) : ℝ) <
      (pathCounter (D.deleteArc i j) i j : ℝ) * (l_hk : ℝ) := by exact_mod_cast hmul
  nlinarith

/-- **Braess-type indirect connectivity increase**: when `pathLength D h k = l_hk`
(`1 ≤ l_hk`), `1 < pathLength (D.deleteArc i j) i j = l_tilde < pathCounter (D.deleteArc i j) i j`,
`pathLength (D.deleteArc i j) h k = l_hk - 1 + l_tilde`, and
`pathCounter (D.deleteArc i j) h k = pathCounter D h k * pathCounter (D.deleteArc i j) i j`, the
`(h, k)` connectivity contribution strictly increases. -/
theorem braess_indirect_connectivity_gt [Fintype V] {D : Digraph V}
    {i j h k : V} {l_hk l_tilde : ℕ}
    (hlen_hk : pathLength D h k = (l_hk : ℕ∞)) (hl_hk : 1 ≤ l_hk)
    (hl1 : (1 : ℕ∞) < pathLength (D.deleteArc i j) i j)
    (hlen_ij : pathLength (D.deleteArc i j) i j = (l_tilde : ℕ∞))
    (hlc : l_tilde < pathCounter (D.deleteArc i j) i j)
    (hlen_hk' : pathLength (D.deleteArc i j) h k = ((l_hk - 1 + l_tilde : ℕ) : ℕ∞))
    (hcnt_hk' : pathCounter (D.deleteArc i j) h k =
      pathCounter D h k * pathCounter (D.deleteArc i j) i j) :
    (pathCounter D h k : ℝ) * invLength (pathLength D h k) <
      (pathCounter (D.deleteArc i j) h k : ℝ) * invLength (pathLength (D.deleteArc i j) h k) := by
  rw [hlen_ij] at hl1
  have hl1_nat : 1 < l_tilde := Nat.cast_lt.mp hl1
  have hmul : l_hk - 1 + l_tilde < pathCounter (D.deleteArc i j) i j * l_hk := by
    have h1 : (l_tilde + 1) * l_hk ≤ pathCounter (D.deleteArc i j) i j * l_hk :=
      Nat.mul_le_mul_right l_hk hlc
    have h2 : l_tilde ≤ l_tilde * l_hk := Nat.le_mul_of_pos_right l_tilde hl_hk
    have h3 : (l_tilde + 1) * l_hk = l_tilde * l_hk + l_hk := by ring
    omega
  exact braess_indirect_connectivity_gt_of_mul_gt hlen_hk hl_hk (by omega) hlen_hk' hcnt_hk' hmul

private def braessAdj (del : Bool) (u v : Fin 7) : Bool :=
  (u == 0 && v == 2) || (!del && u == 2 && v == 3) || (u == 3 && v == 1) ||
  (u == 2 && (v == 4 || v == 5 || v == 6)) || ((u == 4 || u == 5 || u == 6) && v == 3)
private def braessDigraph : Digraph (Fin 7) := ⟨fun u v ↦ braessAdj false u v = true⟩
private def braessPow (del : Bool) : ℕ → Fin 7 → Fin 7 → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v =>
      let s (w : Fin 7) := (if braessAdj del u w then 1 else 0) * braessPow del k w v
      s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6
private def braessReach (u v : Fin 7) : Bool :=
  u == v || (u == 0 && v != 0) ||
  (u == 2 && (v == 1 || v == 3 || v == 4 || v == 5 || v == 6)) ||
  ((u == 4 || u == 5 || u == 6) && (v == 3 || v == 1)) || (u == 3 && v == 1)
private lemma braessDigraph_deleteArc_adj (u v : Fin 7) :
    (braessDigraph.deleteArc 2 3).Adj u v ↔ braessAdj true u v = true := by
  rw [Digraph.deleteArc_adj]
  change (braessAdj false u v = true ∧ ¬(u = 2 ∧ v = 3)) ↔ braessAdj true u v = true
  fin_cases u <;> fin_cases v <;> decide
private lemma braessPow_eq_adjMatrix_pow (del : Bool) (D : Digraph (Fin 7))
    (hD : ∀ u v, D.Adj u v ↔ braessAdj del u v = true) :
    ∀ (k : ℕ) (u v : Fin 7), ((D.adjMatrix ℕ) ^ k) u v = braessPow del k u v := by
  classical intro k; induction k with
  | zero => intro u v; simp [Matrix.one_apply, braessPow]
  | succ k ih =>
    intro u v; rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_seven]
    simp only [D.adjMatrix_apply, hD, ih, braessPow]
private lemma reflTransGen_of_arrowWalk {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : ReflTransGen D.Adj u v := by
  induction p with | nil => exact .refl | cons _ e ih => exact ih.tail e.down
private lemma braessReach_of_reflTransGen {u v : Fin 7}
    (h : ReflTransGen braessDigraph.Adj u v) : braessReach u v = true := by
  induction h using ReflTransGen.head_induction_on with
  | refl => fin_cases v <;> decide
  | @head x y hxy _ ih =>
    exact (by decide : ∀ a b c : Fin 7, braessAdj false a b = true → braessReach b c = true →
      braessReach a c = true) x y v hxy ih
private lemma braess_data_core (del : Bool) (D : Digraph (Fin 7))
    (hD : ∀ a b, D.Adj a b ↔ braessAdj del a b = true) (u v : Fin 7) (q p : ℕ) (hne : u ≠ v)
    (hz : ∀ r ∈ Finset.Ico 1 q, braessPow del r u v = 0)
    (hq : braessPow del q u v = p) (hp : 0 < p) (hq6 : q ≤ 6) :
    pathLength D u v = (q : ℕ∞) ∧ pathCounter D u v = p :=
  (kPathLength_kPathCounter_of_first_nonzero D hne
    (fun r hr1 hr2 ↦ by
      rw [braessPow_eq_adjMatrix_pow del D hD]; exact hz r (Finset.mem_Ico.mpr ⟨hr1, hr2⟩))
    (by rw [braessPow_eq_adjMatrix_pow del D hD]; exact hq) hp).2.2 6 hq6
private lemma braess_cases {u v : Fin 7} (huv : u ≠ v) (hr : braessReach u v ≠ false)
    (hadj' : braessAdj true u v ≠ true) :
    (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 2 ∧ v = 1) ∨
      ((u = 0 ∧ (v = 4 ∨ v = 5 ∨ v = 6)) ∨ ((u = 4 ∨ u = 5 ∨ u = 6) ∧ v = 1)) := by
  revert u v huv hr hadj'; decide

/-- Concrete loopless `Fin 7` witness realizing all conditions of `braess_direct_connectivity_gt`
and `braess_indirect_connectivity_gt` for `(i, j) = (2, 3)` and `(h, k) = (0, 1)`, together with
strict increase `globalConnectivity D < globalConnectivity (D.deleteArc 2 3)`. -/
theorem braess_scenario_witness :
    ∃ D : Digraph (Fin 7),
      D.IsLoopless ∧ D.Adj 2 3 ∧
      pathLength (D.deleteArc 2 3) 2 3 = (2 : ℕ) ∧ pathCounter (D.deleteArc 2 3) 2 3 = 3 ∧
      pathLength D 0 1 = (3 : ℕ) ∧ pathCounter D 0 1 = 1 ∧
      pathLength (D.deleteArc 2 3) 0 1 = (4 : ℕ) ∧ pathCounter (D.deleteArc 2 3) 0 1 = 3 ∧
      (pathCounter D 2 3 : ℝ) * invLength (pathLength D 2 3) <
        (pathCounter (D.deleteArc 2 3) 2 3 : ℝ) * invLength (pathLength (D.deleteArc 2 3) 2 3) ∧
      (pathCounter D 0 1 : ℝ) * invLength (pathLength D 0 1) <
        (pathCounter (D.deleteArc 2 3) 0 1 : ℝ) * invLength (pathLength (D.deleteArc 2 3) 0 1) ∧
      globalConnectivity D < globalConnectivity (D.deleteArc 2 3) := by
  let D := braessDigraph; let D' := D.deleteArc 2 3
  have d0 := braess_data_core false D fun _ _ ↦ Iff.rfl
  have d1 := braess_data_core true D' braessDigraph_deleteArc_adj
  have hloop : D.IsLoopless := fun u hu ↦ by
    change braessAdj false u u = true at hu; revert u hu; decide
  have hadj23 : D.Adj 2 3 := by change braessAdj false 2 3 = true; decide
  have h23' := d1 2 3 2 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h01 := d0 0 1 3 1 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h01' := d1 0 1 4 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h03 := d0 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h03' := d1 0 3 3 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h21 := d0 2 1 2 1 (by decide) (by decide) (by decide) (by decide) (by omega)
  have h21' := d1 2 1 3 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  have hdir_pair := braess_direct_connectivity_gt (D := D) (i := 2) (j := 3) (l_tilde := 2)
    (by decide) hadj23 h23'.1 (by omega) (by rw [h23'.2]; omega)
  have hdir : (pathCounter D 2 3 : ℝ) * invLength (pathLength D 2 3) <
      (pathCounter D' 2 3 : ℝ) * invLength (pathLength D' 2 3) := by
    rw [hdir_pair.1]; exact hdir_pair.2
  have hind : (pathCounter D 0 1 : ℝ) * invLength (pathLength D 0 1) <
      (pathCounter D' 0 1 : ℝ) * invLength (pathLength D' 0 1) :=
    braess_indirect_connectivity_gt h01.1 (by omega) (by rw [h23'.1]; decide) h23'.1
      (by rw [h23'.2]; omega) h01'.1 (by rw [h01'.2, h01.2, h23'.2])
  have hle_all : ∀ u v : Fin 7, u ≠ v →
      (pathCounter D u v : ℝ) * invLength (pathLength D u v) ≤
        (pathCounter D' u v : ℝ) * invLength (pathLength D' u v) := by
    intro u v huv
    by_cases hr : braessReach u v = false
    · have htop : D.edist u v = ⊤ := by
        by_contra hne; obtain ⟨p, _⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top hne
        have := braessReach_of_reflTransGen (reflTransGen_of_arrowWalk p); simp [hr] at this
      have hc0 : pathCounter D u v = 0 :=
        kPathCounter_of_gt (by rw [htop]; exact ENat.natCast_lt_top _)
      rw [hc0, Nat.cast_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) (invLength_nonneg _)
    · by_cases hadj' : D'.Adj u v
      · have h1 := prop_fnnz_of_adj huv ((D.deleteArc_le 2 3) hadj') (show 1 ≤ 6 by omega)
        have h2 := prop_fnnz_of_adj huv hadj' (show 1 ≤ 6 by omega)
        change (kPathCounter D 6 u v : ℝ) * invLength (kPathLength D 6 u v) ≤
          (kPathCounter D' 6 u v : ℝ) * invLength (kPathLength D' 6 u v)
        rw [h1.1, h1.2, h2.1, h2.2]
      · rcases braess_cases huv hr (fun h ↦ hadj' ((braessDigraph_deleteArc_adj u v).mpr h)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hdist2
        · exact le_of_lt hdir
        · exact le_of_lt hind
        · exact le_of_lt (braess_indirect_connectivity_gt h03.1 (by omega)
            (by rw [h23'.1]; decide) h23'.1 (by rw [h23'.2]; omega)
            h03'.1 (by rw [h03'.2, h03.2, h23'.2]))
        · exact le_of_lt (braess_indirect_connectivity_gt h21.1 (by omega)
            (by rw [h23'.1]; decide) h23'.1 (by rw [h23'.2]; omega)
            h21'.1 (by rw [h21'.2, h21.2, h23'.2]))
        · rcases hdist2 with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl | rfl, rfl⟩
          all_goals
            have ha := d0 _ _ 2 1 huv (by decide) (by decide) (by decide) (by omega)
            have hb := d1 _ _ 2 1 huv (by decide) (by decide) (by decide) (by omega)
            rw [ha.1, ha.2, hb.1, hb.2]
  have hglob : globalConnectivity D < globalConnectivity D' := by
    change _ * ∑ u : Fin 7, ∑ v ∈ Finset.univ.erase u, _ <
      _ * ∑ u : Fin 7, ∑ v ∈ Finset.univ.erase u, _
    refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun v hv ↦
        hle_all u v (Finset.ne_of_mem_erase hv).symm) ⟨2, Finset.mem_univ 2,
      Finset.sum_lt_sum (fun v hv ↦ hle_all 2 v (Finset.ne_of_mem_erase hv).symm)
        ⟨3, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 3⟩, hdir⟩⟩) (by norm_num)
  exact ⟨D, hloop, hadj23, h23'.1, h23'.2, h01.1, h01.2, h01'.1, h01'.2, hdir, hind, hglob⟩

end EdgeRemoval

/-! ### Section 4.2: Girvan–Newman-Type Edge-Removal Algorithms -/

section GirvanNewmanAlgorithms

variable {V : Type*} [Fintype V]

/-- The finset of all existing directed arcs `(i, j)` of `D`. -/
noncomputable def existingArcs (D : Digraph V) : Finset (V × V) := by
  classical exact Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
lemma existingArcs_def (D : Digraph V) :
    existingArcs D = by classical exact Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 := rfl
@[simp] theorem mem_existingArcs {D : Digraph V} {p : V × V} :
    p ∈ existingArcs D ↔ D.Adj p.1 p.2 := by classical simp [existingArcs_def]
@[simp] theorem card_existingArcs (D : Digraph V) : #(existingArcs D) = D.arcCount := by
  classical rw [existingArcs_def, D.arcCount_eq_card_filter]

/-- A strongly connected digraph on `≥ 2` vertices has at least one arc. -/
theorem existingArcs_nonempty_of_isStronglyConnected [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (existingArcs D).Nonempty := by
  rw [← Finset.card_pos, card_existingArcs]; by_contra hzero
  exact Digraph.not_isStronglyConnected_bot_of_nontrivial
    ((D.arcCount_eq_zero_iff.mp (by omega)) ▸ hD)

private theorem run_not_isStronglyConnected_of_step [Nontrivial V]
    (step : Digraph V → Digraph V) (run : ℕ → Digraph V → Digraph V)
    (hzero : ∀ D, run 0 D = D) (hsucc : ∀ k D, run (k + 1) D = run k (step D))
    (hle : ∀ D, step D ≤ D)
    (hdec : ∀ D, D.IsStronglyConnected → (step D).arcCount + 1 ≤ D.arcCount) (D : Digraph V) :
    ¬ (run D.arcCount D).IsStronglyConnected := by
  have hrun_le : ∀ k D, run k D ≤ D := fun k ↦ by
    induction k with
    | zero => intro D; rw [hzero]
    | succ k ih => intro D; rw [hsucc]; exact (ih (step D)).trans (hle D)
  have hacc : ∀ k D, (run k D).IsStronglyConnected → (run k D).arcCount + k ≤ D.arcCount := by
    intro k; induction k with
    | zero => intro D _; rw [hzero]; omega
    | succ k ih =>
      intro D hrun; rw [hsucc] at hrun ⊢
      have h1 := ih (step D) hrun
      have h2 := hdec D ((hrun.mono (hrun_le k (step D))).mono (hle D)); omega
  intro hsc; have := hacc D.arcCount D hsc
  exact Digraph.not_isStronglyConnected_bot_of_nontrivial
    ((Digraph.arcCount_eq_zero_iff.mp (by omega : (run D.arcCount D).arcCount = 0)) ▸ hsc)

variable [DecidableEq V]

/-- Step 2 of **Algorithm 1**: selects an arc maximizing $\hat{b}_{i,j}$. -/
noncomputable def alg1SelectArc (D : Digraph V) : Option (V × V) :=
  if h : (existingArcs D).Nonempty then
    some (Classical.choose (Finset.exists_max_image (existingArcs D)
      (fun p ↦ edgeBetweennessCentrality D p.1 p.2) h)) else none
lemma alg1SelectArc_def (D : Digraph V) :
    alg1SelectArc D = if h : (existingArcs D).Nonempty then
      some (Classical.choose (Finset.exists_max_image (existingArcs D)
        (fun p ↦ edgeBetweennessCentrality D p.1 p.2) h)) else none := rfl
theorem alg1SelectArc_eq_some_of_nonempty {D : Digraph V} (h : (existingArcs D).Nonempty) :
    ∃ p : V × V, alg1SelectArc D = some p ∧ p ∈ existingArcs D ∧
      ∀ q ∈ existingArcs D,
        edgeBetweennessCentrality D q.1 q.2 ≤ edgeBetweennessCentrality D p.1 p.2 := by
  simp only [alg1SelectArc_def, h, ↓reduceDIte]
  have hp := Classical.choose_spec (Finset.exists_max_image (existingArcs D)
    (fun p ↦ edgeBetweennessCentrality D p.1 p.2) h)
  exact ⟨_, rfl, hp.1, hp.2⟩

/-- One iteration of **Algorithm 1**. -/
noncomputable def alg1Step (D : Digraph V) : Digraph V := by
  classical exact if D.IsStronglyConnected then
    (match alg1SelectArc D with | some p => D.deleteArc p.1 p.2 | none => D) else D
lemma alg1Step_def (D : Digraph V) :
    alg1Step D = (by classical exact if D.IsStronglyConnected then
      (match alg1SelectArc D with | some p => D.deleteArc p.1 p.2 | none => D) else D) := rfl
theorem alg1Step_le (D : Digraph V) : alg1Step D ≤ D := by
  classical rw [alg1Step_def]; split_ifs
  · cases alg1SelectArc D with | none => exact le_rfl | some p => exact D.deleteArc_le p.1 p.2
  · exact le_rfl
theorem arcCount_alg1Step_of_isStronglyConnected [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (alg1Step D).arcCount + 1 = D.arcCount := by
  classical
  obtain ⟨p, hsel, hmem, _⟩ :=
    alg1SelectArc_eq_some_of_nonempty (existingArcs_nonempty_of_isStronglyConnected hD)
  rw [alg1Step_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD hn), hsel]
  exact D.arcCount_deleteArc_add_one (mem_existingArcs.mp hmem)

/-- Execute `k` iterations of **Algorithm 1** starting from `D`. -/
noncomputable def alg1Run : ℕ → Digraph V → Digraph V
  | 0, D => D | k + 1, D => alg1Run k (alg1Step D)
@[simp] theorem alg1Run_zero (D : Digraph V) : alg1Run 0 D = D := rfl
@[simp] theorem alg1Run_succ (k : ℕ) (D : Digraph V) :
    alg1Run (k + 1) D = alg1Run k (alg1Step D) := rfl
theorem alg1Run_le (k : ℕ) (D : Digraph V) : alg1Run k D ≤ D := by
  induction k generalizing D with
  | zero => exact le_rfl | succ k ih => exact (ih (alg1Step D)).trans (alg1Step_le D)
/-- **Termination of Algorithm 1**. -/
theorem alg1Run_not_isStronglyConnected [Nontrivial V] (D : Digraph V) :
    ¬ (alg1Run D.arcCount D).IsStronglyConnected :=
  run_not_isStronglyConnected_of_step alg1Step alg1Run alg1Run_zero alg1Run_succ alg1Step_le
    (fun _ hD ↦ le_of_eq (arcCount_alg1Step_of_isStronglyConnected hD)) D

/-- Existing arcs of `D` attaining the maximum edge betweenness centrality. -/
noncomputable def maxBetweennessArcs (D : Digraph V) : Finset (V × V) := by
  classical exact if h : (existingArcs D).Nonempty then
    (let M := (existingArcs D).sup' h fun p ↦ edgeBetweennessCentrality D p.1 p.2
     (existingArcs D).filter fun p ↦ edgeBetweennessCentrality D p.1 p.2 = M) else ∅
lemma maxBetweennessArcs_def (D : Digraph V) :
    maxBetweennessArcs D = (by classical exact if h : (existingArcs D).Nonempty then
      (let M := (existingArcs D).sup' h fun p ↦ edgeBetweennessCentrality D p.1 p.2
       (existingArcs D).filter fun p ↦ edgeBetweennessCentrality D p.1 p.2 = M) else ∅) := rfl
theorem maxBetweennessArcs_nonempty {D : Digraph V} (h : (existingArcs D).Nonempty) :
    (maxBetweennessArcs D).Nonempty := by
  classical simp only [maxBetweennessArcs_def, h, ↓reduceDIte]
  obtain ⟨p₀, hp₀, hmax⟩ :=
    Finset.exists_max_image (existingArcs D) (fun p ↦ edgeBetweennessCentrality D p.1 p.2) h
  exact ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, le_antisymm
    (Finset.le_sup' (fun p : V × V ↦ edgeBetweennessCentrality D p.1 p.2) hp₀)
    (Finset.sup'_le h _ hmax)⟩⟩

/-- Step 2 of **Algorithm 2**: maximizes $\hat{b}_{i,j}$, tie-broken by min
$\hat{h}_{i,j}$. -/
noncomputable def alg2SelectArc (D : Digraph V) : Option (V × V) :=
  if h : (maxBetweennessArcs D).Nonempty then
    some (Classical.choose (Finset.exists_min_image (maxBetweennessArcs D)
      (fun p ↦ edgeConnectivityCentrality D p.1 p.2) h)) else none
lemma alg2SelectArc_def (D : Digraph V) :
    alg2SelectArc D = if h : (maxBetweennessArcs D).Nonempty then
      some (Classical.choose (Finset.exists_min_image (maxBetweennessArcs D)
        (fun p ↦ edgeConnectivityCentrality D p.1 p.2) h)) else none := rfl
theorem alg2SelectArc_eq_some_of_nonempty {D : Digraph V} (h : (existingArcs D).Nonempty) :
    ∃ p : V × V, alg2SelectArc D = some p ∧ p ∈ existingArcs D ∧
      (∀ q ∈ existingArcs D,
        edgeBetweennessCentrality D q.1 q.2 ≤ edgeBetweennessCentrality D p.1 p.2) ∧
      (∀ q ∈ existingArcs D,
        edgeBetweennessCentrality D q.1 q.2 = edgeBetweennessCentrality D p.1 p.2 →
          edgeConnectivityCentrality D p.1 p.2 ≤ edgeConnectivityCentrality D q.1 q.2) := by
  classical
  have hmax_ne := maxBetweennessArcs_nonempty h
  simp only [alg2SelectArc_def, hmax_ne, ↓reduceDIte]
  set p := Classical.choose (Finset.exists_min_image (maxBetweennessArcs D)
    (fun p ↦ edgeConnectivityCentrality D p.1 p.2) hmax_ne)
  have hp := Classical.choose_spec (Finset.exists_min_image (maxBetweennessArcs D)
    (fun p ↦ edgeConnectivityCentrality D p.1 p.2) hmax_ne)
  have hmem : p ∈ maxBetweennessArcs D := hp.1
  simp only [maxBetweennessArcs_def, h, ↓reduceDIte, Finset.mem_filter] at hmem
  refine ⟨p, rfl, hmem.1, fun q hq ↦ ?_, fun q hq hbeq ↦ hp.2 q ?_⟩
  · rw [hmem.2]; exact Finset.le_sup' (fun r : V × V ↦ edgeBetweennessCentrality D r.1 r.2) hq
  · simp only [maxBetweennessArcs_def, h, ↓reduceDIte, Finset.mem_filter]
    exact ⟨hq, hbeq.trans hmem.2⟩

/-- One iteration of **Algorithm 2**. -/
noncomputable def alg2Step (D : Digraph V) : Digraph V := by
  classical exact if D.IsStronglyConnected then
    (match alg2SelectArc D with | some p => D.deleteArc p.1 p.2 | none => D) else D
lemma alg2Step_def (D : Digraph V) :
    alg2Step D = (by classical exact if D.IsStronglyConnected then
      (match alg2SelectArc D with | some p => D.deleteArc p.1 p.2 | none => D) else D) := rfl
theorem alg2Step_le (D : Digraph V) : alg2Step D ≤ D := by
  classical rw [alg2Step_def]; split_ifs
  · cases alg2SelectArc D with | none => exact le_rfl | some p => exact D.deleteArc_le p.1 p.2
  · exact le_rfl
theorem arcCount_alg2Step_of_isStronglyConnected [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : (alg2Step D).arcCount + 1 = D.arcCount := by
  classical
  obtain ⟨p, hsel, hmem, _, _⟩ :=
    alg2SelectArc_eq_some_of_nonempty (existingArcs_nonempty_of_isStronglyConnected hD)
  rw [alg2Step_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD hn), hsel]
  exact D.arcCount_deleteArc_add_one (mem_existingArcs.mp hmem)

/-- Execute `k` iterations of **Algorithm 2** starting from `D`. -/
noncomputable def alg2Run : ℕ → Digraph V → Digraph V
  | 0, D => D | k + 1, D => alg2Run k (alg2Step D)
@[simp] theorem alg2Run_zero (D : Digraph V) : alg2Run 0 D = D := rfl
@[simp] theorem alg2Run_succ (k : ℕ) (D : Digraph V) :
    alg2Run (k + 1) D = alg2Run k (alg2Step D) := rfl
theorem alg2Run_le (k : ℕ) (D : Digraph V) : alg2Run k D ≤ D := by
  induction k generalizing D with
  | zero => exact le_rfl | succ k ih => exact (ih (alg2Step D)).trans (alg2Step_le D)

/-- **Termination of Algorithm 2**. -/
theorem alg2Run_not_isStronglyConnected [Nontrivial V] (D : Digraph V) :
    ¬ (alg2Run D.arcCount D).IsStronglyConnected :=
  run_not_isStronglyConnected_of_step alg2Step alg2Run alg2Run_zero alg2Run_succ alg2Step_le
    (fun _ hD ↦ le_of_eq (arcCount_alg2Step_of_isStronglyConnected hD)) D

end GirvanNewmanAlgorithms

/-! ### Remark 4: Strong Connectivity via `L` and `C` and Exactness at `D.diam ≤ K` -/

section Remark4

/-- **Remark 4**: `D` is strongly connected iff every entry of `L` is finite. -/
theorem isStronglyConnected_iff_forall_pathLength_ne_top {V : Type*} [Fintype V] (D : Digraph V) :
    D.IsStronglyConnected ↔ ∀ i j : V, pathLength D i j ≠ ⊤ := by
  simp only [pathLength_eq_edist]; rw [D.isStronglyConnected_iff_ediam_ne_top]
  refine ⟨fun hne i j htop ↦ hne (top_le_iff.mp (htop ▸ D.edist_le_ediam)), fun hall htop ↦ ?_⟩
  by_cases hV : Nonempty V
  · obtain ⟨i, j, hij⟩ := D.exists_edist_eq_ediam_of_finite; exact hall i j (hij.trans htop)
  · have : IsEmpty V := not_nonempty_iff.mp hV; rw [D.ediam_eq_iSup_prod] at htop; simp at htop

/-- **Remark 4**: `D` is strongly connected iff every entry of `C` is positive. -/
theorem isStronglyConnected_iff_forall_pathCounter_pos {V : Type*} [Fintype V] (D : Digraph V) :
    D.IsStronglyConnected ↔ ∀ i j : V, 0 < pathCounter D i j := by
  rw [isStronglyConnected_iff_forall_pathLength_ne_top]
  refine forall₂_congr fun i j ↦ ?_
  rw [pathLength_eq_edist]; change D.edist i j ≠ ⊤ ↔ 0 < kPathCounter D (Fintype.card V - 1) i j
  rw [kPathCounter_pos_iff]
  exact ⟨edist_le_card_sub_one_of_ne_top, fun h ↦ ne_top_of_le_ne_top (ENat.natCast_ne_top _) h⟩

/-- **Remark 4**: on the complete loopless digraph on `Fin 3` (`D.diam = 1`),
`D.deleteArc 0 1` stays strongly connected while `kPathLength = ⊤` and `kPathCounter = 0` at
`K = D.diam`. -/
theorem kPathLength_deleteArc_top_while_isStronglyConnected :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧ D.diam = 1 ∧
      (D.deleteArc 0 1).IsStronglyConnected ∧
      kPathLength (D.deleteArc 0 1) D.diam 0 1 = ⊤ ∧
      kPathCounter (D.deleteArc 0 1) D.diam 0 1 = 0 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u ≠ v⟩
  have hsc : D.IsStronglyConnected := fun u v ↦
    if h : u = v then h ▸ ReflTransGen.refl else ReflTransGen.single h
  have hdiam : D.diam = 1 := by
    have hed : D.ediam = 1 := le_antisymm
      (Digraph.ediam_le_iff.mpr fun u v ↦ by
        by_cases h : u = v
        · subst h; simp
        · rw [D.edist_eq_one_of_adj_of_ne h h])
      ((D.edist_eq_one_of_adj_of_ne (by decide) (by decide) : D.edist 0 1 = 1) ▸ D.edist_le_ediam)
    rw [D.diam_def, hed]; rfl
  have hsc' : (D.deleteArc 0 1).IsStronglyConnected := fun u v ↦ by
    by_cases huv : u = v
    · exact huv ▸ ReflTransGen.refl
    · by_cases h01 : u = 0 ∧ v = 1
      · obtain ⟨rfl, rfl⟩ := h01
        exact (ReflTransGen.single (b := (2 : Fin 3))
          (by rw [Digraph.deleteArc_adj]; exact ⟨by decide, by decide⟩)).tail
          (by rw [Digraph.deleteArc_adj]; exact ⟨by decide, by decide⟩)
      · exact ReflTransGen.single (by rw [Digraph.deleteArc_adj]; exact ⟨huv, h01⟩)
  have hgt : (D.diam : ℕ∞) < (D.deleteArc 0 1).edist 0 1 := by
    rw [hdiam]; by_contra hle; push Not at hle
    have h1 := le_antisymm hle
      (Order.one_le_iff_pos.mpr ((D.deleteArc 0 1).edist_pos_of_ne (by decide)))
    exact (Digraph.deleteArc_adj D 0 1 0 1 |>.mp
      ((D.deleteArc 0 1).edist_eq_one_iff.mp h1).1).2 ⟨rfl, rfl⟩
  exact ⟨D, fun _ h ↦ h rfl, hsc, hdiam, hsc', kPathLength_of_gt hgt, kPathCounter_of_gt hgt⟩

private lemma edist_le_of_diam_le {V : Type*} [Finite V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {K : ℕ} (hK : D.diam ≤ K) (i j : V) : D.edist i j ≤ (K : ℕ∞) :=
  calc D.edist i j ≤ D.ediam := D.edist_le_ediam
    _ = (D.diam : ℕ∞) := hD.natCast_diam_eq_ediam.symm
    _ ≤ (K : ℕ∞) := Nat.cast_le.mpr hK

section DiamExactness

variable {V : Type*} [Fintype V]

/-- **Remark 4**: for strongly connected `D` with `D.diam ≤ K`, $L^{(K)} = L$. -/
theorem kPathLength_eq_pathLength_of_diam_le {D : Digraph V} (hD : D.IsStronglyConnected) {K : ℕ}
    (hK : D.diam ≤ K) (i j : V) : kPathLength D K i j = pathLength D i j := by
  rw [kPathLength_of_le (edist_le_of_diam_le hD hK i j), pathLength_eq_edist]

/-- **Remark 4**: for strongly connected `D` with `D.diam ≤ K`, $C^{(K)} = C$. -/
theorem kPathCounter_eq_pathCounter_of_diam_le {D : Digraph V} (hD : D.IsStronglyConnected) {K : ℕ}
    (hK : D.diam ≤ K) (i j : V) : kPathCounter D K i j = pathCounter D i j := by
  have hleK := edist_le_of_diam_le hD hK i j
  change kPathCounter D K i j = kPathCounter D (Fintype.card V - 1) i j
  rw [kPathCounter_of_le hleK, kPathCounter_of_le (edist_le_card_sub_one_of_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top K) hleK))]

variable [DecidableEq V]

/-- **Remark 4**: for strongly connected `D` with `D.diam ≤ K`,
$c^{(K)}_{\mathcal{G}} = c_{\mathcal{G}}$. -/
theorem globalKConnectivity_eq_of_diam_le {D : Digraph V} (hD : D.IsStronglyConnected) {K : ℕ}
    (hK : D.diam ≤ K) : globalKConnectivity D K = globalConnectivity D := by
  change _ * ∑ i : V, ∑ j ∈ Finset.univ.erase i, _ = _ * ∑ i : V, ∑ j ∈ Finset.univ.erase i, _
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kPathCounter_eq_pathCounter_of_diam_le hD hK i j,
    kPathLength_eq_pathLength_of_diam_le hD hK i j]; rfl

/-- **Remark 4**: for strongly connected `D` with `D.diam ≤ K`,
$e^{(K)}_{\mathcal{G}} = e_{\mathcal{G}}$. -/
theorem globalKEfficiency_eq_of_diam_le {D : Digraph V} (hD : D.IsStronglyConnected) {K : ℕ}
    (hK : D.diam ≤ K) : globalKEfficiency D K = globalEfficiency D := by
  change _ * ∑ i : V, ∑ j ∈ Finset.univ.erase i, _ = _ * ∑ i : V, ∑ j ∈ Finset.univ.erase i, _
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [kPathLength_eq_pathLength_of_diam_le hD hK i j]; rfl

/-- **Remark 4**: for strongly connected `D` with `D.diam ≤ K`,
$\hat{b}^{(K)}_{i,j} = \hat{b}_{i,j}$. -/
theorem edgeKBetweennessCentrality_eq_of_diam_le {D : Digraph V} (hD : D.IsStronglyConnected)
    {K : ℕ} (hK : D.diam ≤ K) (i j : V) :
    edgeKBetweennessCentrality D K i j = edgeBetweennessCentrality D i j := by
  rw [edgeBetweennessCentrality_def, edgeKBetweennessCentrality_def,
    edgeKBetweennessCentrality_def]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hleK := edist_le_of_diam_le hD hK h k
  have hleN := edist_le_card_sub_one_of_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top K) hleK)
  rw [kPathCounter_of_le hleK, kPathCounter_of_le hleN,
    kShortestPathsThroughArc_of_le hleK, kShortestPathsThroughArc_of_le hleN]

end DiamExactness

end Remark4

/-! ### Remark 5: Symmetric Arc-Pair Deletion, Undirected Algorithms, and Upper-Triangular Sums -/

section Remark5

variable {V : Type*}

/-- **Remark 5**: symmetric arc-pair deletion
$\mathcal{G} \setminus \{e(i \to j), e(j \to i)\}$. -/
def deleteSymmetricArcPair (D : Digraph V) (i j : V) : Digraph V := (D.deleteArc i j).deleteArc j i
lemma deleteSymmetricArcPair_def (D : Digraph V) (i j : V) :
    deleteSymmetricArcPair D i j = (D.deleteArc i j).deleteArc j i := rfl
@[simp] theorem deleteSymmetricArcPair_adj (D : Digraph V) (i j u v : V) :
    (deleteSymmetricArcPair D i j).Adj u v ↔
      D.Adj u v ∧ ¬(u = i ∧ v = j) ∧ ¬(u = j ∧ v = i) := by
  simp [deleteSymmetricArcPair_def, Digraph.deleteArc_adj, and_assoc]
theorem deleteSymmetricArcPair_le (D : Digraph V) (i j : V) : deleteSymmetricArcPair D i j ≤ D :=
  ((D.deleteArc i j).deleteArc_le j i).trans (D.deleteArc_le i j)
theorem deleteSymmetricArcPair_comm (D : Digraph V) (i j : V) :
    deleteSymmetricArcPair D i j = deleteSymmetricArcPair D j i := by
  ext u v; simp only [deleteSymmetricArcPair_adj]; tauto
theorem isLoopless_deleteSymmetricArcPair {D : Digraph V} (hD : D.IsLoopless) (i j : V) :
    (deleteSymmetricArcPair D i j).IsLoopless := hD.anti (deleteSymmetricArcPair_le D i j)

/-- Symmetric arc-pair deletion preserves symmetry (`D.IsSymmetric`). -/
theorem isSymmetric_deleteSymmetricArcPair {D : Digraph V} (hD : D.IsSymmetric) (i j : V) :
    (deleteSymmetricArcPair D i j).IsSymmetric := by
  intro u v huv; rw [deleteSymmetricArcPair_adj] at huv ⊢
  exact ⟨hD huv.1, fun ⟨h1, h2⟩ ↦ huv.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ huv.2.1 ⟨h2, h1⟩⟩

/-- In a loopless symmetric digraph, deleting `{e(i → j), e(j → i)}` decreases `arcCount` by `2`.
-/
theorem arcCount_deleteSymmetricArcPair [Fintype V] {D : Digraph V}
    (hloopless : D.IsLoopless) (hsymm : D.IsSymmetric) {i j : V} (hadj : D.Adj i j) :
    (deleteSymmetricArcPair D i j).arcCount + 2 = D.arcCount := by
  have hne : i ≠ j := hloopless.ne_of_adj hadj
  have hadj' : (D.deleteArc i j).Adj j i := by
    rw [Digraph.deleteArc_adj]; exact ⟨hsymm hadj, fun ⟨h1, _⟩ ↦ hne h1.symm⟩
  have h1 := D.arcCount_deleteArc_add_one hadj
  have h2 := (D.deleteArc i j).arcCount_deleteArc_add_one hadj'
  rw [deleteSymmetricArcPair_def]; omega

private lemma arcCount_deleteSymmetricArcPair_add_one_le [Fintype V] {D : Digraph V}
    {i j : V} (hadj : D.Adj i j) : (deleteSymmetricArcPair D i j).arcCount + 1 ≤ D.arcCount := by
  have h1 := D.arcCount_deleteArc_add_one hadj; rw [deleteSymmetricArcPair_def]
  by_cases hadj' : (D.deleteArc i j).Adj j i
  · have h2 := (D.deleteArc i j).arcCount_deleteArc_add_one hadj'; omega
  · rw [Digraph.deleteArc_of_not_adj hadj']; omega

/-- **Remark 5**: in a symmetric digraph, `maxBetweennessArcs D` is symmetric
under arc reversal. -/
theorem maxBetweennessArcs_symm_of_isSymmetric [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) {i j : V} :
    (i, j) ∈ maxBetweennessArcs D ↔ (j, i) ∈ maxBetweennessArcs D := by
  classical rw [maxBetweennessArcs_def]; split_ifs with h
  · simp only [Finset.mem_filter, mem_existingArcs,
      edgeBetweennessCentrality_symm_of_isSymmetric hD i j]
    exact ⟨fun ⟨hadj, heq⟩ ↦ ⟨hD hadj, heq⟩, fun ⟨hadj, heq⟩ ↦ ⟨hD hadj, heq⟩⟩
  · simp

private lemma undirected_run_symm_and_term [Fintype V]
    (sel : Digraph V → Option (V × V)) (step : Digraph V → Digraph V)
    (run : ℕ → Digraph V → Digraph V) (hzero : ∀ D, run 0 D = D)
    (hsucc : ∀ k D, run (k + 1) D = run k (step D))
    (hstep : ∀ D, step D = by classical exact if D.IsStronglyConnected then
      (match sel D with | some p => deleteSymmetricArcPair D p.1 p.2 | none => D) else D) :
    (∀ {D : Digraph V}, D.IsSymmetric → ∀ k, (run k D).IsSymmetric) ∧
    (∀ [Nontrivial V],
      (∀ D : Digraph V, D.IsStronglyConnected → ∃ p, sel D = some p ∧ p ∈ existingArcs D) →
      ∀ D : Digraph V, ¬ (run D.arcCount D).IsStronglyConnected) := by
  classical
  refine ⟨fun {D} hD k ↦ ?_, fun hsel D ↦ ?_⟩
  · induction k generalizing D with
    | zero => rw [hzero]; exact hD
    | succ k ih =>
      rw [hsucc]; apply ih; rw [hstep]; split_ifs
      · cases sel D with
        | none => exact hD | some p => exact isSymmetric_deleteSymmetricArcPair hD p.1 p.2
      · exact hD
  · refine run_not_isStronglyConnected_of_step step run hzero hsucc (fun E ↦ ?_) (fun E hE ↦ ?_) D
    · rw [hstep]; split_ifs
      · cases sel E with
        | none => exact le_rfl | some p => exact deleteSymmetricArcPair_le E p.1 p.2
      · exact le_rfl
    · obtain ⟨p, hp, hmem⟩ := hsel E hE
      rw [hstep, ite_eq_left_iff.mpr (fun hn ↦ absurd hE hn), hp]
      exact arcCount_deleteSymmetricArcPair_add_one_le (mem_existingArcs.mp hmem)

section UndirectedAlgorithms

variable [Fintype V] [DecidableEq V]

/-- One iteration of undirected **Algorithm 1**. -/
noncomputable def undirectedAlg1Step (D : Digraph V) : Digraph V := by
  classical exact if D.IsStronglyConnected then
    (match alg1SelectArc D with | some p => deleteSymmetricArcPair D p.1 p.2 | none => D) else D
/-- Execute `k` iterations of undirected **Algorithm 1** starting from `D`. -/
noncomputable def undirectedAlg1Run : ℕ → Digraph V → Digraph V
  | 0, D => D | k + 1, D => undirectedAlg1Run k (undirectedAlg1Step D)

/-- Undirected **Algorithm 1** preserves symmetry across all iterations. -/
theorem isSymmetric_undirectedAlg1Run {D : Digraph V} (hD : D.IsSymmetric) (k : ℕ) :
    (undirectedAlg1Run k D).IsSymmetric :=
  (undirected_run_symm_and_term alg1SelectArc undirectedAlg1Step undirectedAlg1Run
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)).1 hD k

/-- **Termination of undirected Algorithm 1**. -/
theorem undirectedAlg1Run_not_isStronglyConnected [Nontrivial V] (D : Digraph V) :
    ¬ (undirectedAlg1Run D.arcCount D).IsStronglyConnected :=
  (undirected_run_symm_and_term alg1SelectArc undirectedAlg1Step undirectedAlg1Run
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)).2 (fun _ hE ↦
      let ⟨p, hs, hm, _⟩ :=
        alg1SelectArc_eq_some_of_nonempty (existingArcs_nonempty_of_isStronglyConnected hE)
      ⟨p, hs, hm⟩) D

/-- One iteration of undirected **Algorithm 2**. -/
noncomputable def undirectedAlg2Step (D : Digraph V) : Digraph V := by
  classical exact if D.IsStronglyConnected then
    (match alg2SelectArc D with | some p => deleteSymmetricArcPair D p.1 p.2 | none => D) else D
/-- Execute `k` iterations of undirected **Algorithm 2** starting from `D`. -/
noncomputable def undirectedAlg2Run : ℕ → Digraph V → Digraph V
  | 0, D => D | k + 1, D => undirectedAlg2Run k (undirectedAlg2Step D)

/-- Undirected **Algorithm 2** preserves symmetry across all iterations. -/
theorem isSymmetric_undirectedAlg2Run {D : Digraph V} (hD : D.IsSymmetric) (k : ℕ) :
    (undirectedAlg2Run k D).IsSymmetric :=
  (undirected_run_symm_and_term alg2SelectArc undirectedAlg2Step undirectedAlg2Run
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)).1 hD k

/-- **Termination of undirected Algorithm 2**. -/
theorem undirectedAlg2Run_not_isStronglyConnected [Nontrivial V] (D : Digraph V) :
    ¬ (undirectedAlg2Run D.arcCount D).IsStronglyConnected :=
  (undirected_run_symm_and_term alg2SelectArc undirectedAlg2Step undirectedAlg2Run
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)).2 (fun _ hE ↦
      let ⟨p, hs, hm, _, _⟩ :=
        alg2SelectArc_eq_some_of_nonempty (existingArcs_nonempty_of_isStronglyConnected hE)
      ⟨p, hs, hm⟩) D

end UndirectedAlgorithms

section UpperTriangular

variable [Fintype V] [LinearOrder V]

private theorem sum_offDiag_eq_two_mul_upper_tri (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j =
      2 * ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
  have hsplit : ∀ i : V,
      Finset.univ.erase i = Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· < i) := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt.trans or_comm
  have hdisj : ∀ i : V, Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· < i)) :=
    fun _ ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hlower : ∑ i : V, ∑ j ∈ Finset.univ.filter (· < i), f i j =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), f i j := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hf j i]
  calc ∑ i : V, ∑ j ∈ Finset.univ.erase i, f i j
      = ∑ i : V, ((∑ j ∈ Finset.univ.filter (i < ·), f i j) +
          ∑ j ∈ Finset.univ.filter (· < i), f i j) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i, Finset.sum_union (hdisj i)]
    _ = _ := by rw [Finset.sum_add_distrib, hlower, two_mul]

/-- **Remark 5**: strictly upper triangular formula for global $K$-efficiency. -/
theorem globalKEfficiency_eq_upper_tri_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric)
    (K : ℕ) :
    globalKEfficiency D K = (2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), invLength (kPathLength D K i j) := by
  have hsum := sum_offDiag_eq_two_mul_upper_tri (fun i j ↦ invLength (kPathLength D K i j))
    (fun i j ↦ by rw [kPathLength_symm_of_isSymmetric hD K i j])
  change (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) * _ = _; rw [hsum]; ring

/-- **Remark 5**: strictly upper triangular formula for global efficiency. -/
theorem globalEfficiency_eq_upper_tri_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) :
    globalEfficiency D = (2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·), invLength (pathLength D i j) :=
  globalKEfficiency_eq_upper_tri_of_isSymmetric hD (Fintype.card V - 1)

/-- **Remark 5**: strictly upper triangular formula for global $K$-connectivity.
-/
theorem globalKConnectivity_eq_upper_tri_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric)
    (K : ℕ) :
    globalKConnectivity D K = (2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·),
        (kPathCounter D K i j : ℝ) * invLength (kPathLength D K i j) := by
  have hsum := sum_offDiag_eq_two_mul_upper_tri
    (fun i j ↦ (kPathCounter D K i j : ℝ) * invLength (kPathLength D K i j))
    (fun i j ↦ by
      rw [kPathCounter_symm_of_isSymmetric hD K i j, kPathLength_symm_of_isSymmetric hD K i j])
  change (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) * _ = _; rw [hsum]; ring

/-- **Remark 5**: strictly upper triangular formula for global connectivity. -/
theorem globalConnectivity_eq_upper_tri_of_isSymmetric {D : Digraph V} (hD : D.IsSymmetric) :
    globalConnectivity D = (2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))) *
      ∑ i : V, ∑ j ∈ Finset.univ.filter (i < ·),
        (pathCounter D i j : ℝ) * invLength (pathLength D i j) :=
  globalKConnectivity_eq_upper_tri_of_isSymmetric hD (Fintype.card V - 1)

end UpperTriangular

end Remark5

end Papers.arxiv_2509_03230
