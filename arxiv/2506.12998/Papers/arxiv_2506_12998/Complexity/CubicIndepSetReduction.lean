module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2506_12998.Complexity.CubicIndepSet
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# NP-Hardness of Maximum Independent Set on 3-Regular Graphs

Completes the polynomial-time reduction from `Cslib.Complexity.ThreeSATThree` to
`CubicIndependentSet` (Maximum Independent Set on simple 3-regular graphs with `≥ 4` vertices,
Alimonti & Kann 2000, cited in `main.tex:699–701`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2506_12998.threeSATThreeToCubic`: total polynomial-time reduction mapping any
  `CNF ℕ` to an `IsCubic` graph instance via 6-cycle variable gadgets, clause cliques, and
  `padToCubic`.

## Main results

* `Papers.arxiv_2506_12998.threeSATThreeToCubic_isCubic`: every output is a valid 3-regular
  simple graph with `≥ 4` vertices.
* `Papers.arxiv_2506_12998.threeSATThreeToCubic_mem_iff`: correctness of the reduction.
* `Papers.arxiv_2506_12998.cubicIndependentSet_npHard`:
  `NPHard encCubicGraphInstance CubicIndependentSet`.
-/

public section

namespace Papers.arxiv_2506_12998

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### `zipIdx` and `occurrences` helpers -/

private theorem mem_zipIdx_getElem {α : Type*} {l : List α} {a : α} {i : ℕ}
    (h : (a, i) ∈ l.zipIdx) : ∃ hi : i < l.length, l[i] = a := by
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hget
  refine ⟨hget.2 ▸ hj, ?_⟩
  cases hget.2
  exact hget.1

private theorem getElem_mem_zipIdx {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    (l[i], i) ∈ l.zipIdx := by
  have hi' : i < l.zipIdx.length := by simpa using hi
  have hget : l.zipIdx[i] = (l[i], i) := by simp
  exact hget ▸ List.getElem_mem hi'

private theorem nodup_zipIdx {α : Type*} (l : List α) : l.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j h
  have := congrArg Prod.snd h
  simp only [List.getElem_zipIdx, zero_add] at this
  exact Fin.ext this

private theorem nodup_occurrences {V : Type*} (φ : CNF V) : (occurrences φ).Nodup := by
  unfold occurrences
  rw [List.nodup_flatMap]
  refine ⟨fun c _ ↦ List.Nodup.map (fun a b h ↦ by
      have h1 : a.2 = b.2 := congrArg Occurrence.pos h
      have h2 : a.1 = b.1 := congrArg Occurrence.lit h
      exact Prod.ext h2 h1) (nodup_zipIdx _), ?_⟩
  refine List.Pairwise.imp_of_mem (fun {a b} ha hb hne ↦ ?_) (nodup_zipIdx _)
  rw [Function.onFun, List.disjoint_left]
  intro x hx1 hx2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
  obtain ⟨_, _, h⟩ := List.mem_map.mp hx2
  have hc2 : a.2 = b.2 := (congrArg Occurrence.clause h).symm
  obtain ⟨ha_lt, ha_eq⟩ := mem_zipIdx_getElem ha
  obtain ⟨hb_lt, hb_eq⟩ := mem_zipIdx_getElem hb
  have ha1 : a.1 = b.1 := by
    rw [← ha_eq, ← hb_eq]
    congr 1
  exact hne (Prod.ext ha1 hc2)

/-! ### Step 1: Reduction from `ThreeSATThree` to max-degree-3 graphs -/

private def cycleEdges (nV : ℕ) : List (ℕ × ℕ) :=
  (List.range nV).flatMap fun vi ↦
    [(6 * vi, 6 * vi + 1), (6 * vi + 1, 6 * vi + 2), (6 * vi + 2, 6 * vi + 3),
     (6 * vi + 3, 6 * vi + 4), (6 * vi + 4, 6 * vi + 5), (6 * vi, 6 * vi + 5)]

private def conflictEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let V := φ.distinctVars
  let nV := V.length
  let occs := occurrences φ
  occs.zipIdx.map fun p ↦
    let o := p.1
    let oi := p.2
    let vi := V.idxOf o.lit.1
    let r := ((occs.take oi).filter fun o' ↦ decide (o'.lit.1 = o.lit.1)).length
    (6 * vi + (if o.lit.2 then 2 * r + 1 else 2 * r), 6 * nV + oi)

private def cliqueEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  let nV := φ.distinctVars.length
  let occs := occurrences φ
  occs.zipIdx.flatMap fun p ↦
    ((occs.zipIdx).filter fun q ↦ decide (p.2 < q.2 ∧ p.1.clause = q.1.clause)).map fun q ↦
      (6 * nV + p.2, 6 * nV + q.2)

private def rawEdges (φ : CNF ℕ) : List (ℕ × ℕ) :=
  cycleEdges φ.distinctVars.length ++ conflictEdges φ ++ cliqueEdges φ

private def k4Edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

private def k4Yes : CubicGraphInstance := ⟨4, k4Edges, 1⟩
private def k4No : CubicGraphInstance := ⟨4, k4Edges, 2⟩

private def isValidThreeSATThree (φ : CNF ℕ) : Bool :=
  (φ.all fun c ↦ decide (1 ≤ c.length ∧ c.length ≤ 3)) &&
    (φ.distinctVars.all fun v ↦
      decide ((φ.vars.filter fun w ↦ decide (w = v)).length ≤ 3))

/-- Total polynomial-time reduction from `ThreeSATThree` to `CubicIndependentSet`. -/
def threeSATThreeToCubic (φ : CNF ℕ) : CubicGraphInstance :=
  if φ.isEmpty then k4Yes
  else if isValidThreeSATThree φ then
    padToCubic (6 * φ.distinctVars.length + (occurrences φ).length)
      (rawEdges φ) (3 * φ.distinctVars.length + φ.length)
  else k4No

/-! ### Combinatorial properties of `rawEdges` -/

private theorem isValidThreeSATThree_iff (φ : CNF ℕ) :
    isValidThreeSATThree φ = true ↔
      (∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) := by
  unfold isValidThreeSATThree
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  have hcount : ∀ v, (φ.vars.filter fun w ↦ decide (w = v)).length = φ.vars.count v := by
    intro v
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    congr 1
  simp_rw [hcount]
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨hc, fun v ↦ ?_⟩
    by_cases hmem : v ∈ φ.distinctVars
    · exact hv v hmem
    · have hnot : v ∉ φ.vars := by simpa [CNF.mem_distinctVars] using hmem
      rw [List.count_eq_zero.mpr hnot]; omega
  · rintro ⟨hc, hv⟩
    exact ⟨hc, fun v _ ↦ hv v⟩

private theorem occ_rank_lt {φ : CNF ℕ} (hcnt : ∀ v, φ.vars.count v ≤ 3)
    {oi : ℕ} (hoi : oi < (occurrences φ).length) :
    (((occurrences φ).take oi).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[oi].lit.1)).length < 3 := by
  have hsplit : occurrences φ =
      (occurrences φ).take oi ++ (occurrences φ)[oi] :: (occurrences φ).drop (oi + 1) := by
    conv_lhs => rw [← List.take_append_drop oi (occurrences φ)]
    rw [List.drop_eq_getElem_cons hoi]
  have hlen_all : ((occurrences φ).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[oi].lit.1)).length =
      φ.vars.count (occurrences φ)[oi].lit.1 := by
    rw [← map_occurrences, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  have hstep : ((occurrences φ).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[oi].lit.1)).length =
      (((occurrences φ).take oi).filter fun o' ↦
        decide (o'.lit.1 = (occurrences φ)[oi].lit.1)).length + 1 +
        (((occurrences φ).drop (oi + 1)).filter fun o' ↦
          decide (o'.lit.1 = (occurrences φ)[oi].lit.1)).length := by
    conv_lhs => arg 1; arg 2; rw [hsplit]
    rw [List.filter_append, List.filter_cons, List.length_append]
    simp only [decide_true, ↓reduceIte, List.length_cons]
    omega
  have hle := hcnt (occurrences φ)[oi].lit.1
  omega

private theorem occ_rank_lt_of_lt {φ : CNF ℕ} {i j : ℕ}
    (hi : i < (occurrences φ).length) (hj : j < (occurrences φ).length) (hij : i < j)
    (heq : (occurrences φ)[i].lit.1 = (occurrences φ)[j].lit.1) :
    (((occurrences φ).take i).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[i].lit.1)).length <
    (((occurrences φ).take j).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[j].lit.1)).length := by
  rw [heq]
  have hsplit : (occurrences φ).take j =
      (occurrences φ).take i ++ ((occurrences φ).take j).drop i := by
    have : ((occurrences φ).take j).take i = (occurrences φ).take i := by
      rw [List.take_take, Nat.min_eq_left hij.le]
    rw [← this, List.take_append_drop]
  have hmem : (occurrences φ)[i] ∈ ((occurrences φ).take j).drop i := by
    have hlen : 0 < (((occurrences φ).take j).drop i).length := by simp; omega
    have hget : (((occurrences φ).take j).drop i)[0] = (occurrences φ)[i] := by simp
    rw [← hget]
    exact List.getElem_mem hlen
  have hpos : 0 < ((((occurrences φ).take j).drop i).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[j].lit.1)).length := by
    rw [List.length_pos_iff_exists_mem]
    exact ⟨(occurrences φ)[i], List.mem_filter.mpr ⟨hmem, by simpa using heq⟩⟩
  have hadd : (((occurrences φ).take j).filter fun o' ↦
      decide (o'.lit.1 = (occurrences φ)[j].lit.1)).length =
      (((occurrences φ).take i).filter fun o' ↦
        decide (o'.lit.1 = (occurrences φ)[j].lit.1)).length +
        ((((occurrences φ).take j).drop i).filter fun o' ↦
          decide (o'.lit.1 = (occurrences φ)[j].lit.1)).length := by
    conv_lhs => arg 1; arg 2; rw [hsplit]
    rw [List.filter_append, List.length_append]
  omega

private theorem rawEdges_props {φ : CNF ℕ}
    (hcl : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3) (hcnt : ∀ v, φ.vars.count v ≤ 3) :
    (rawEdges φ).Nodup ∧
      (∀ e ∈ rawEdges φ, e.1 < e.2 ∧ e.2 < 6 * φ.distinctVars.length + (occurrences φ).length) ∧
      (∀ v < 6 * φ.distinctVars.length + (occurrences φ).length,
        CubicGraphInstance.edgeDegree (rawEdges φ) v ≤ 3) := by
  have hocc_var : ∀ o ∈ (occurrences φ), o.lit.1 ∈ φ.distinctVars := by
    intro o ho
    rw [CNF.mem_distinctVars, ← map_occurrences]
    exact List.mem_map.mpr ⟨o, ho, rfl⟩
  have hcyc_valid : ∀ e ∈ cycleEdges φ.distinctVars.length, e.1 < e.2 ∧
    e.2 < 6 * φ.distinctVars.length := by
    intro e he
    obtain ⟨vi, hvi, hmem⟩ := List.mem_flatMap.mp he
    rw [List.mem_range] at hvi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hconf_valid : ∀ e ∈ conflictEdges φ, e.1 < 6 * φ.distinctVars.length ∧
    6 * φ.distinctVars.length ≤ e.2 ∧
      e.2 < (6 * φ.distinctVars.length + (occurrences φ).length) := by
    intro e he
    obtain ⟨⟨o, oi⟩, hp, rfl⟩ := List.mem_map.mp he
    obtain ⟨hoi, ho_get⟩ := mem_zipIdx_getElem hp
    have hvi : φ.distinctVars.idxOf o.lit.1 < φ.distinctVars.length :=
      List.idxOf_lt_length_of_mem (hocc_var o (ho_get ▸ List.getElem_mem hoi))
    have hr : (((occurrences φ).take oi).filter fun o' ↦ decide (o'.lit.1 =
      o.lit.1)).length < 3 := by
      rw [← ho_get]; exact occ_rank_lt hcnt hoi
    cases hb : o.lit.2 <;> simp [hb] <;> omega
  have hcliq_valid : ∀ e ∈ cliqueEdges φ, 6 * φ.distinctVars.length ≤ e.1 ∧ e.1 < e.2 ∧
    e.2 < (6 * φ.distinctVars.length + (occurrences φ).length) := by
    intro e he
    obtain ⟨⟨o₁, i₁⟩, _, he1⟩ := List.mem_flatMap.mp he
    obtain ⟨⟨o₂, i₂⟩, hp₂, rfl⟩ := List.mem_map.mp he1
    rw [List.mem_filter] at hp₂
    simp only [decide_eq_true_eq] at hp₂
    obtain ⟨hi₂, _⟩ := mem_zipIdx_getElem hp₂.1
    dsimp only at hp₂ ⊢
    omega
  have hcyc_nodup : (cycleEdges φ.distinctVars.length).Nodup := by
    rw [cycleEdges, List.nodup_flatMap]
    refine ⟨fun vi _ ↦ ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        List.nodup_nil, and_true, not_or]
      repeat' constructor
      all_goals (intro h; omega)
    · refine List.Pairwise.imp_of_mem (fun {v₁ v₂} _ _ hne ↦ ?_) List.nodup_range
      rw [Function.onFun, List.disjoint_left]
      intro e h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h2 with h | h | h | h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  have hconf_nodup : (conflictEdges φ).Nodup := by
    unfold conflictEdges
    rw [List.nodup_map_iff_inj_on (nodup_zipIdx _)]
    intro p₁ hp₁ p₂ hp₂ heq
    have h2 : p₁.2 = p₂.2 := by have := congrArg Prod.snd heq; dsimp only at this; omega
    obtain ⟨h1_lt, h1_eq⟩ := mem_zipIdx_getElem hp₁
    obtain ⟨h2_lt, h2_eq⟩ := mem_zipIdx_getElem hp₂
    have h1 : p₁.1 = p₂.1 := by rw [← h1_eq, ← h2_eq]; congr 1
    exact Prod.ext h1 h2
  have hcliq_nodup : (cliqueEdges φ).Nodup := by
    rw [cliqueEdges, List.nodup_flatMap]
    refine ⟨fun p _ ↦ ?_, ?_⟩
    · rw [List.nodup_map_iff_inj_on ((nodup_zipIdx _).filter _)]
      intro q₁ hq₁ q₂ hq₂ heq
      have h2 : q₁.2 = q₂.2 := by have := congrArg Prod.snd heq; dsimp only at this; omega
      obtain ⟨h1_lt, h1_eq⟩ := mem_zipIdx_getElem (List.mem_filter.mp hq₁).1
      obtain ⟨h2_lt, h2_eq⟩ := mem_zipIdx_getElem (List.mem_filter.mp hq₂).1
      exact Prod.ext (by rw [← h1_eq, ← h2_eq]; congr 1) h2
    · refine List.Pairwise.imp_of_mem (fun {p₁ p₂} hp₁ hp₂ hne ↦ ?_) (nodup_zipIdx _)
      rw [Function.onFun, List.disjoint_left]
      intro e h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨_, _, heq⟩ := List.mem_map.mp h2
      have hp2 : p₁.2 = p₂.2 := by have := congrArg Prod.fst heq; dsimp only at this; omega
      obtain ⟨h1_lt, h1_eq⟩ := mem_zipIdx_getElem hp₁
      obtain ⟨h2_lt, h2_eq⟩ := mem_zipIdx_getElem hp₂
      exact hne (Prod.ext (by rw [← h1_eq, ← h2_eq]; congr 1) hp2)
  have hraw_nodup : (rawEdges φ).Nodup := by
    unfold rawEdges
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hcyc_nodup, hconf_nodup, fun e₁ h1 e₂ h2 heq ↦ by
      subst heq; have := (hcyc_valid e₁ h1).2; have := (hconf_valid e₁ h2).2.1; omega⟩,
      hcliq_nodup, fun e₁ h1 e₂ h2 heq ↦ by
        subst heq
        rcases List.mem_append.mp h1 with hc | hf
        · have := (hcyc_valid e₁ hc).1; have := (hcyc_valid e₁ hc).2
          have := (hcliq_valid e₁ h2).1; omega
        · have := (hconf_valid e₁ hf).1; have := (hcliq_valid e₁ h2).1; omega⟩
  have hraw_valid : ∀ e ∈ rawEdges φ, e.1 < e.2 ∧
    e.2 < (6 * φ.distinctVars.length + (occurrences φ).length) := by
    intro e he
    rcases List.mem_append.mp he with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact ⟨(hcyc_valid e h1).1, by have := (hcyc_valid e h1).2; omega⟩
      · exact ⟨by have := hconf_valid e h2; omega, (hconf_valid e h2).2.2⟩
    · exact ⟨(hcliq_valid e h3).2.1, (hcliq_valid e h3).2.2⟩
  have hraw_deg : ∀ v < (6 * φ.distinctVars.length +
    (occurrences φ).length), CubicGraphInstance.edgeDegree (rawEdges φ) v ≤ 3 := by
    intro v hv
    unfold rawEdges
    rw [CubicGraphInstance.edgeDegree_append, CubicGraphInstance.edgeDegree_append]
    by_cases hv_cyc : v < 6 * φ.distinctVars.length
    · have hdeg_cliq : CubicGraphInstance.edgeDegree (cliqueEdges φ) v = 0 := by
        rw [CubicGraphInstance.edgeDegree_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; have := hcliq_valid e he; simp; omega
      have hdeg_cyc : CubicGraphInstance.edgeDegree (cycleEdges φ.distinctVars.length) v = 2 := by
        unfold cycleEdges
        rw [CubicGraphInstance.edgeDegree_flatMap]
        set vi := v / 6
        set rem := v % 6
        have hvi : vi < φ.distinctVars.length := by omega
        rw [list_sum_map_eq_single (List.range φ.distinctVars.length) List.nodup_range _
          (List.mem_range.mpr hvi)]
        · have hveq : v = 6 * vi + rem := by omega
          have hrem : rem < 6 := Nat.mod_lt _ (by omega)
          have hcyc_deg : ∀ (a r : ℕ), r < 6 →
              CubicGraphInstance.edgeDegree
                [(6 * a, 6 * a + 1), (6 * a + 1, 6 * a + 2), (6 * a + 2, 6 * a + 3),
                 (6 * a + 3, 6 * a + 4), (6 * a + 4, 6 * a + 5), (6 * a, 6 * a + 5)]
                (6 * a + r) = 2 := by
            intro a r hr
            rw [CubicGraphInstance.edgeDegree_eq]
            interval_cases r <;> simp
          rw [hveq]; exact hcyc_deg vi rem hrem
        · intro u _ hne
          rw [CubicGraphInstance.edgeDegree_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
      have hdeg_conf : CubicGraphInstance.edgeDegree (conflictEdges φ) v ≤ 1 := by
        rw [CubicGraphInstance.edgeDegree_eq]
        rw [← List.toFinset_card_of_nodup (hconf_nodup.filter _), Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        rw [List.mem_toFinset, List.mem_filter] at he₁ he₂
        simp only [decide_eq_true_eq] at he₁ he₂
        have hv1 : e₁.1 = v := he₁.2.resolve_right (by have := (hconf_valid e₁ he₁.1).2.1; omega)
        have hv2 : e₂.1 = v := he₂.2.resolve_right (by have := (hconf_valid e₂ he₂.1).2.1; omega)
        obtain ⟨⟨o₁, i₁⟩, hp₁, rfl⟩ := List.mem_map.mp he₁.1
        obtain ⟨⟨o₂, i₂⟩, hp₂, rfl⟩ := List.mem_map.mp he₂.1
        obtain ⟨hi₁, ho₁⟩ := mem_zipIdx_getElem hp₁
        obtain ⟨hi₂, ho₂⟩ := mem_zipIdx_getElem hp₂
        have hr₁ : (((occurrences φ).take i₁).filter fun o' ↦ decide (o'.lit.1 =
          o₁.lit.1)).length < 3 := by
          rw [← ho₁]; exact occ_rank_lt hcnt hi₁
        have hr₂ : (((occurrences φ).take i₂).filter fun o' ↦ decide (o'.lit.1 =
          o₂.lit.1)).length < 3 := by
          rw [← ho₂]; exact occ_rank_lt hcnt hi₂
        have heq1 : 6 * φ.distinctVars.idxOf o₁.lit.1 + (if o₁.lit.2 then
              2 * (((occurrences φ).take i₁).filter fun o' ↦ decide (o'.lit.1 =
                o₁.lit.1)).length + 1
            else 2 * (((occurrences φ).take i₁).filter fun o' ↦ decide (o'.lit.1 =
              o₁.lit.1)).length) =
            6 * φ.distinctVars.idxOf o₂.lit.1 + (if o₂.lit.2 then
              2 * (((occurrences φ).take i₂).filter fun o' ↦ decide (o'.lit.1 =
                o₂.lit.1)).length + 1
            else 2 * (((occurrences φ).take i₂).filter fun o' ↦ decide (o'.lit.1 =
              o₂.lit.1)).length) :=
          hv1.trans hv2.symm
        have hvi_eq : φ.distinctVars.idxOf o₁.lit.1 = φ.distinctVars.idxOf o₂.lit.1 := by
          cases hb1 : o₁.lit.2 <;> cases hb2 : o₂.lit.2 <;> simp [hb1, hb2] at heq1 <;> omega
        have hvar_eq : o₁.lit.1 = o₂.lit.1 := by
          have hm1 := hocc_var o₁ (ho₁ ▸ List.getElem_mem hi₁)
          have hm2 := hocc_var o₂ (ho₂ ▸ List.getElem_mem hi₂)
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
          rw [← h1, ← h2]; congr 1
        have hr_eq : (((occurrences φ).take i₁).filter fun o' ↦ decide (o'.lit.1 =
          o₁.lit.1)).length =
            (((occurrences φ).take i₂).filter fun o' ↦ decide (o'.lit.1 = o₂.lit.1)).length := by
          cases hb1 : o₁.lit.2 <;> cases hb2 : o₂.lit.2 <;> simp [hb1, hb2] at heq1 <;> omega
        have hi_eq : i₁ = i₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := occ_rank_lt_of_lt hi₁ hi₂ hlt (by rw [ho₁, ho₂, hvar_eq])
            rw [ho₁, ho₂] at this; omega
          · have := occ_rank_lt_of_lt hi₂ hi₁ hgt (by rw [ho₁, ho₂, hvar_eq])
            rw [ho₁, ho₂] at this; omega
        subst hi_eq
        have ho_eq : o₁ = o₂ := ho₁.symm.trans ho₂
        subst ho_eq
        rfl
      omega
    · have hdeg_cyc : CubicGraphInstance.edgeDegree (cycleEdges φ.distinctVars.length) v = 0 := by
        rw [CubicGraphInstance.edgeDegree_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he; have := hcyc_valid e he; simp; omega
      have hdeg_conf : CubicGraphInstance.edgeDegree (conflictEdges φ) v ≤ 1 := by
        rw [CubicGraphInstance.edgeDegree_eq]
        rw [← List.toFinset_card_of_nodup (hconf_nodup.filter _), Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        rw [List.mem_toFinset, List.mem_filter] at he₁ he₂
        simp only [decide_eq_true_eq] at he₁ he₂
        have hv1 : e₁.2 = v := he₁.2.resolve_left (by have := (hconf_valid e₁ he₁.1).1; omega)
        have hv2 : e₂.2 = v := he₂.2.resolve_left (by have := (hconf_valid e₂ he₂.1).1; omega)
        obtain ⟨⟨o₁, i₁⟩, hp₁, rfl⟩ := List.mem_map.mp he₁.1
        obtain ⟨⟨o₂, i₂⟩, hp₂, rfl⟩ := List.mem_map.mp he₂.1
        have hi_eq : i₁ = i₂ := by dsimp only at hv1 hv2; omega
        subst hi_eq
        obtain ⟨_, ho₁⟩ := mem_zipIdx_getElem hp₁
        obtain ⟨_, ho₂⟩ := mem_zipIdx_getElem hp₂
        have ho_eq : o₁ = o₂ := ho₁.symm.trans ho₂
        subst ho_eq
        rfl
      have hdeg_cliq : CubicGraphInstance.edgeDegree (cliqueEdges φ) v ≤ 2 := by
        set oi := v - 6 * φ.distinctVars.length
        have hoi : oi < (occurrences φ).length := by omega
        set o₀ := (occurrences φ)[oi]
        obtain ⟨hc_lt, hp_lt, _⟩ := mem_occurrences.mp (List.getElem_mem hoi)
        have hcl_le : φ[o₀.clause].length ≤ 3 := (hcl _ (List.getElem_mem hc_lt)).2
        rw [CubicGraphInstance.edgeDegree_eq]
        rw [← List.toFinset_card_of_nodup (hcliq_nodup.filter _)]
        let S := ((cliqueEdges φ).filter fun e ↦ decide (e.1 = v ∨ e.2 = v)).toFinset
        let toPos : ℕ × ℕ → ℕ := fun e ↦
          let k := if e.1 =
            v then e.2 - 6 * φ.distinctVars.length else e.1 - 6 * φ.distinctVars.length
          ((occurrences φ).getD k default).pos
        have hmem_k : ∀ e ∈ cliqueEdges φ, (e.1 = v ∨ e.2 = v) →
            let k := if e.1 =
              v then e.2 - 6 * φ.distinctVars.length else e.1 - 6 * φ.distinctVars.length
            ∃ hk : k < (occurrences φ).length, k ≠ oi ∧ ((occurrences φ)[k]'hk).clause = o₀.clause ∧
              e = (min v (6 * φ.distinctVars.length + k), max v (6 * φ.distinctVars.length +
                k)) := by
          intro e he hv'
          obtain ⟨⟨o₁, i₁⟩, hp₁, h1⟩ := List.mem_flatMap.mp he
          obtain ⟨⟨o₂, i₂⟩, hp₂, rfl⟩ := List.mem_map.mp h1
          rw [List.mem_filter] at hp₂; simp only [decide_eq_true_eq] at hp₂
          obtain ⟨hi₁, hget1⟩ := mem_zipIdx_getElem hp₁
          obtain ⟨hi₂, hget2⟩ := mem_zipIdx_getElem hp₂.1
          rcases hv' with hv1 | hv2
          · dsimp only at hv1 ⊢
            have hi1_eq : i₁ = oi := by omega
            have ho1_eq : o₁ = o₀ := by subst hi1_eq; exact hget1.symm
            simp only [hv1, ↓reduceIte, Nat.add_sub_cancel_left]
            refine ⟨hi₂, by have := hp₂.2.1; omega, by rw [hget2, ← hp₂.2.2, ho1_eq], ?_⟩
            ext <;> dsimp only <;> have := hp₂.2.1 <;> omega
          · dsimp only at hv2 ⊢
            have h1ne : ¬ (6 * φ.distinctVars.length + i₁ = v) := by have := hp₂.2.1; omega
            have hi2_eq : i₂ = oi := by omega
            have ho2_eq : o₂ = o₀ := by subst hi2_eq; exact hget2.symm
            simp only [h1ne, ↓reduceIte, Nat.add_sub_cancel_left]
            refine ⟨hi₁, by have := hp₂.2.1; omega, by rw [hget1, hp₂.2.2, ho2_eq], ?_⟩
            ext <;> dsimp only <;> have := hp₂.2.1 <;> omega
        have hS_sub : S.image toPos ⊆ (Finset.range φ[o₀.clause].length).erase o₀.pos := by
          intro p hp
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
          rw [List.mem_toFinset, List.mem_filter] at he
          simp only [decide_eq_true_eq] at he
          obtain ⟨hk, hkne, hcl_eq, _⟩ := hmem_k e he.1 he.2
          set k := if e.1 = v then e.2 - 6 * φ.distinctVars.length
            else e.1 - 6 * φ.distinctVars.length
          have hgd : (occurrences φ).getD k default = (occurrences φ)[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
          dsimp only [toPos]; rw [hgd]
          rw [Finset.mem_erase, Finset.mem_range]
          obtain ⟨_, hk_pos_lt, hk_lit⟩ := mem_occurrences.mp (List.getElem_mem hk)
          have hne_pos : (occurrences φ)[k].pos ≠ o₀.pos := by
            intro hpeq
            have hocc_eq : (occurrences φ)[k] = o₀ := by
              obtain ⟨hc1, hp1, hk_lit⟩ := mem_occurrences.mp (List.getElem_mem hk)
              obtain ⟨hc2, hp2, ho_lit⟩ := mem_occurrences.mp (List.getElem_mem hoi)
              have hcl_k : (occurrences φ)[k].clause = (occurrences φ)[oi].clause := hcl_eq
              have hpos_k : (occurrences φ)[k].pos = (occurrences φ)[oi].pos := hpeq
              cases h1 : (occurrences φ)[k] with
              | mk c₁ p₁ l₁ =>
                cases h2 : (occurrences φ)[oi] with
                | mk c₂ p₂ l₂ =>
                  simp only [h1, h2] at hc1 hp1 hk_lit hc2 hp2 ho_lit hcl_k hpos_k
                  subst hcl_k; subst hpos_k
                  change ({ clause := c₁, pos := p₁, lit := l₁ } : Occurrence ℕ) =
                    (occurrences φ)[oi]
                  rw [h2, hk_lit, ho_lit]
            exact hkne ((List.Nodup.getElem_inj_iff (nodup_occurrences φ)).mp hocc_eq)
          have hlen_eq : φ[(occurrences φ)[k].clause].length = φ[o₀.clause].length :=
            congrArg List.length (by congr 1)
          exact ⟨hne_pos, by omega⟩
        have hS_inj : Set.InjOn toPos S := by
          intro e₁ he₁ e₂ he₂ hpeq
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at he₁ he₂
          simp only [decide_eq_true_eq] at he₁ he₂
          obtain ⟨hk₁, _, hcl₁, heq₁⟩ := hmem_k e₁ he₁.1 he₁.2
          obtain ⟨hk₂, _, hcl₂, heq₂⟩ := hmem_k e₂ he₂.1 he₂.2
          set k₁ := if e₁.1 =
            v then e₁.2 - 6 * φ.distinctVars.length else e₁.1 - 6 * φ.distinctVars.length
          set k₂ := if e₂.1 =
            v then e₂.2 - 6 * φ.distinctVars.length else e₂.1 - 6 * φ.distinctVars.length
          have hgd1 : (occurrences φ).getD k₁ default = (occurrences φ)[k₁] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁]; rfl
          have hgd2 : (occurrences φ).getD k₂ default = (occurrences φ)[k₂] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂]; rfl
          dsimp only [toPos] at hpeq; rw [hgd1, hgd2] at hpeq
          have hocc_eq : (occurrences φ)[k₁] = (occurrences φ)[k₂] := by
            obtain ⟨_, _, hl1⟩ := mem_occurrences.mp (List.getElem_mem hk₁)
            obtain ⟨_, _, hl2⟩ := mem_occurrences.mp (List.getElem_mem hk₂)
            have hc12 : (occurrences φ)[k₁].clause = (occurrences φ)[k₂].clause :=
              hcl₁.trans hcl₂.symm
            cases h1 : (occurrences φ)[k₁] with
            | mk c₁ p₁ l₁ =>
              cases h2 : (occurrences φ)[k₂] with
              | mk c₂ p₂ l₂ =>
                simp only [h1, h2] at hc12 hpeq hl1 hl2
                subst hc12; subst hpeq
                rw [hl1, hl2]
          have hk_eq : k₁ = k₂ := (List.Nodup.getElem_inj_iff (nodup_occurrences φ)).mp hocc_eq
          rw [heq₁, heq₂, hk_eq]
        have hcard_eq : S.card = (S.image toPos).card := (Finset.card_image_of_injOn hS_inj).symm
        have herase : ((Finset.range φ[o₀.clause].length).erase o₀.pos).card =
            φ[o₀.clause].length - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hp_lt), Finset.card_range]
        calc S.card = (S.image toPos).card := hcard_eq
          _ ≤ ((Finset.range φ[o₀.clause].length).erase o₀.pos).card := Finset.card_le_card hS_sub
          _ = φ[o₀.clause].length - 1 := herase
          _ ≤ 2 := by omega
      omega
  exact ⟨hraw_nodup, hraw_valid, hraw_deg⟩

private theorem rawEdges_indep_iff {φ : CNF ℕ}
    (hcnt : ∀ v, φ.vars.count v ≤ 3) :
    (∃ I₀ : Finset ℕ,
      (∀ v ∈ I₀, v < 6 * φ.distinctVars.length + (occurrences φ).length) ∧
      (∀ e ∈ rawEdges φ, ¬ (e.1 ∈ I₀ ∧ e.2 ∈ I₀)) ∧
      3 * φ.distinctVars.length + φ.length ≤ I₀.card) ↔ φ.Satisfiable := by
  have hocc_var : ∀ o ∈ (occurrences φ), o.lit.1 ∈ φ.distinctVars := by
    intro o ho; rw [CNF.mem_distinctVars, ← map_occurrences]; exact List.mem_map.mpr ⟨o, ho, rfl⟩
  constructor
  · rintro ⟨I₀, hIv, hIe, hcard⟩
    have hcyc_edge : ∀ vi < φ.distinctVars.length, ∀ e ∈ [(6*vi, 6*vi+1), (6*vi+1, 6*vi+2), (6*vi+2,
      6*vi+3),
        (6*vi+3, 6*vi+4), (6*vi+4, 6*vi+5), (6*vi, 6*vi+5)], ¬ (e.1 ∈ I₀ ∧ e.2 ∈ I₀) := by
      intro vi hvi e he
      apply hIe e
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      exact List.mem_flatMap.mpr ⟨vi, List.mem_range.mpr hvi, he⟩
    let cycSlice (vi : ℕ) : Finset ℕ := I₀.filter fun v ↦ 6 * vi ≤ v ∧ v < 6 * vi + 6
    let clSlice (ci : ℕ) : Finset ℕ := I₀.filter fun v ↦
      6 * φ.distinctVars.length ≤ v ∧
        ((occurrences φ).getD (v - 6 * φ.distinctVars.length) default).clause = ci
    have hpair_le : ∀ a b, ¬ (a ∈ I₀ ∧ b ∈ I₀) → (I₀.filter fun v ↦ v = a ∨ v = b).card ≤ 1 := by
      intro a b hne
      rw [Finset.card_le_one]
      intro x hx y hy; rw [Finset.mem_filter] at hx hy
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
      · rfl
      · exact False.elim (hne ⟨hx.1, hy.1⟩)
      · exact False.elim (hne ⟨hy.1, hx.1⟩)
      · rfl
    have hcyc_sub : ∀ vi, cycSlice vi ⊆ (I₀.filter fun v ↦ v = 6 * vi ∨ v = 6 * vi + 1) ∪
        ((I₀.filter fun v ↦ v = 6 * vi + 2 ∨ v = 6 * vi + 3) ∪
         (I₀.filter fun v ↦ v = 6 * vi + 4 ∨ v = 6 * vi + 5)) := by
      intro vi v hv
      rw [Finset.mem_filter] at hv; simp only [Finset.mem_union, Finset.mem_filter]
      have : v = 6 * vi ∨ v = 6 * vi + 1 ∨ v = 6 * vi + 2 ∨ v = 6 * vi + 3 ∨
          v = 6 * vi + 4 ∨ v = 6 * vi + 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hv.1, Or.inl rfl⟩
      · exact Or.inl ⟨hv.1, Or.inr rfl⟩
      · exact Or.inr (Or.inl ⟨hv.1, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨hv.1, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨hv.1, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨hv.1, Or.inr rfl⟩)
    have hcyc_le : ∀ vi < φ.distinctVars.length, (cycSlice vi).card ≤ 3 := by
      intro vi hvi
      have c1 := hpair_le _ _ (hcyc_edge vi hvi (6 * vi, 6 * vi + 1) (by simp))
      have c2 := hpair_le _ _ (hcyc_edge vi hvi (6 * vi + 2, 6 * vi + 3) (by simp))
      have c3 := hpair_le _ _ (hcyc_edge vi hvi (6 * vi + 4, 6 * vi + 5) (by simp))
      dsimp only at c1 c2 c3
      have hle := (Finset.card_le_card (hcyc_sub vi)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    have hcl_le : ∀ ci < φ.length, (clSlice ci).card ≤ 1 := by
      intro ci _
      rw [Finset.card_le_one]
      intro v₁ hv₁ v₂ hv₂
      rw [Finset.mem_filter] at hv₁ hv₂
      by_contra hne
      have hi1 : v₁ - 6 * φ.distinctVars.length < (occurrences φ).length := by
        have := hIv v₁ hv₁.1; omega
      have hi2 : v₂ - 6 * φ.distinctVars.length < (occurrences φ).length := by
        have := hIv v₂ hv₂.1; omega
      have hgd1 : (occurrences φ).getD (v₁ - 6 * φ.distinctVars.length) default =
        (occurrences φ)[v₁ - 6 * φ.distinctVars.length] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
      have hgd2 : (occurrences φ).getD (v₂ - 6 * φ.distinctVars.length) default =
        (occurrences φ)[v₂ - 6 * φ.distinctVars.length] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
      have hceq : (occurrences φ)[v₁ - 6 * φ.distinctVars.length].clause =
        (occurrences φ)[v₂ - 6 * φ.distinctVars.length].clause := by
        rw [← hgd1, ← hgd2, hv₁.2.2, hv₂.2.2]
      have hmem_cliq : ∀ {a b : ℕ} (ha : a < (occurrences φ).length)
        (hb : b < (occurrences φ).length), a < b →
          (occurrences φ)[a].clause = (occurrences φ)[b].clause →
            (6 * φ.distinctVars.length + a, 6 * φ.distinctVars.length + b) ∈ rawEdges φ := by
        intro a b ha hb hab hce
        refine List.mem_append_right _ ?_
        unfold cliqueEdges
        refine List.mem_flatMap.mpr ⟨((occurrences φ)[a], a), getElem_mem_zipIdx ha,
          List.mem_map.mpr ⟨((occurrences φ)[b], b), List.mem_filter.mpr
            ⟨getElem_mem_zipIdx hb, by simp [hab, hce]⟩, rfl⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have he := hmem_cliq hi1 hi2 (by omega) hceq
        have hv1eq : 6 * φ.distinctVars.length + (v₁ - 6 * φ.distinctVars.length) = v₁ := by omega
        have hv2eq : 6 * φ.distinctVars.length + (v₂ - 6 * φ.distinctVars.length) = v₂ := by omega
        rw [hv1eq, hv2eq] at he
        exact hIe _ he ⟨hv₁.1, hv₂.1⟩
      · have he := hmem_cliq hi2 hi1 (by omega) hceq.symm
        have hv1eq : 6 * φ.distinctVars.length + (v₁ - 6 * φ.distinctVars.length) = v₁ := by omega
        have hv2eq : 6 * φ.distinctVars.length + (v₂ - 6 * φ.distinctVars.length) = v₂ := by omega
        rw [hv1eq, hv2eq] at he
        exact hIe _ he ⟨hv₂.1, hv₁.1⟩
    have hcov : I₀ ⊆ (Finset.range φ.distinctVars.length).biUnion cycSlice ∪
        (Finset.range φ.length).biUnion clSlice := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
      by_cases hlt : v < 6 * φ.distinctVars.length
      · exact Or.inl ⟨v / 6, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hv, by omega, by omega⟩⟩
      · right
        have hi : v - 6 * φ.distinctVars.length < (occurrences φ).length := by
          have := hIv v hv; omega
        have hgd : (occurrences φ).getD (v - 6 * φ.distinctVars.length) default =
          (occurrences φ)[v - 6 * φ.distinctVars.length] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
        obtain ⟨hc_lt, _, _⟩ := mem_occurrences.mp (List.getElem_mem hi)
        exact ⟨(occurrences φ)[v - 6 * φ.distinctVars.length].clause, Finset.mem_range.mpr hc_lt,
          Finset.mem_filter.mpr ⟨hv, by omega, by rw [hgd]⟩⟩
    have hsum_le : I₀.card ≤
        (∑ vi ∈ Finset.range φ.distinctVars.length, (cycSlice vi).card) +
        (∑ ci ∈ Finset.range φ.length, (clSlice ci).card) := by
      calc I₀.card ≤ ((Finset.range φ.distinctVars.length).biUnion cycSlice ∪
              (Finset.range φ.length).biUnion clSlice).card := Finset.card_le_card hcov
        _ ≤ ((Finset.range φ.distinctVars.length).biUnion cycSlice).card +
              ((Finset.range φ.length).biUnion clSlice).card := Finset.card_union_le _ _
        _ ≤ (∑ vi ∈ Finset.range φ.distinctVars.length, (cycSlice vi).card) +
              (∑ ci ∈ Finset.range φ.length, (clSlice ci).card) :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
    have hsum_cyc_ub : ∑ vi ∈ Finset.range φ.distinctVars.length, (cycSlice vi).card ≤
      3 * φ.distinctVars.length := by
      calc _ ≤ ∑ _vi ∈ Finset.range φ.distinctVars.length, 3 :=
            Finset.sum_le_sum fun vi hvi ↦ hcyc_le vi (Finset.mem_range.mp hvi)
        _ = 3 * φ.distinctVars.length := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    have hsum_cl_ub : ∑ ci ∈ Finset.range φ.length, (clSlice ci).card ≤ φ.length := by
      calc _ ≤ ∑ _ci ∈ Finset.range φ.length, 1 :=
            Finset.sum_le_sum fun ci hci ↦ hcl_le ci (Finset.mem_range.mp hci)
        _ = φ.length := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hcyc_eq3 : ∀ vi < φ.distinctVars.length, (cycSlice vi).card = 3 := by
      intro vi hvi
      have hsum_eq : ∑ u ∈ Finset.range φ.distinctVars.length, (cycSlice u).card =
        3 * φ.distinctVars.length := by omega
      by_contra hne
      have hlt : (cycSlice vi).card < 3 := lt_of_le_of_ne (hcyc_le vi hvi) hne
      have hstrict : ∑ u ∈ Finset.range φ.distinctVars.length,
        (cycSlice u).card < ∑ _u ∈ Finset.range φ.distinctVars.length, 3 :=
        Finset.sum_lt_sum (fun u hu ↦ hcyc_le u (Finset.mem_range.mp hu))
          ⟨vi, Finset.mem_range.mpr hvi, hlt⟩
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hstrict
      omega
    have hcl_eq1 : ∀ ci < φ.length, (clSlice ci).card = 1 := by
      intro ci hci
      have hsum_eq : ∑ u ∈ Finset.range φ.length, (clSlice u).card = φ.length := by omega
      by_contra hne
      have hlt : (clSlice ci).card < 1 := lt_of_le_of_ne (hcl_le ci hci) hne
      have hstrict : ∑ u ∈ Finset.range φ.length, (clSlice u).card <
          ∑ _u ∈ Finset.range φ.length, 1 :=
        Finset.sum_lt_sum (fun u hu ↦ hcl_le u (Finset.mem_range.mp hu))
          ⟨ci, Finset.mem_range.mpr hci, hlt⟩
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hstrict
      omega
    have hcyc_parity : ∀ vi < φ.distinctVars.length,
        (6 * vi ∈ I₀ → 6 * vi + 2 ∈ I₀ ∧ 6 * vi + 4 ∈ I₀) ∧
        (6 * vi ∉ I₀ → 6 * vi + 1 ∈ I₀ ∧ 6 * vi + 3 ∈ I₀ ∧ 6 * vi + 5 ∈ I₀) := by
      intro vi hvi
      have h01 := hcyc_edge vi hvi (6 * vi, 6 * vi + 1) (by simp)
      have h12 := hcyc_edge vi hvi (6 * vi + 1, 6 * vi + 2) (by simp)
      have h23 := hcyc_edge vi hvi (6 * vi + 2, 6 * vi + 3) (by simp)
      have h34 := hcyc_edge vi hvi (6 * vi + 3, 6 * vi + 4) (by simp)
      have h45 := hcyc_edge vi hvi (6 * vi + 4, 6 * vi + 5) (by simp)
      have h05 := hcyc_edge vi hvi (6 * vi, 6 * vi + 5) (by simp)
      have h3 := hcyc_eq3 vi hvi
      have c01 := hpair_le _ _ h01
      have c23 := hpair_le _ _ h23
      have c45 := hpair_le _ _ h45
      dsimp only at c01 c23 c45
      have hle := (Finset.card_le_card (hcyc_sub vi)).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      have hnonemp : ∀ a b, (I₀.filter fun v ↦ v = a ∨ v = b).card = 1 → a ∈ I₀ ∨ b ∈ I₀ := by
        intro a b hc
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (I₀.filter fun v ↦ v = a ∨ v = b).card)
        rw [Finset.mem_filter] at hx
        rcases hx.2 with rfl | rfl
        · exact Or.inl hx.1
        · exact Or.inr hx.1
      have p01 := hnonemp (6 * vi) (6 * vi + 1) (by omega)
      have p23 := hnonemp (6 * vi + 2) (6 * vi + 3) (by omega)
      have p45 := hnonemp (6 * vi + 4) (6 * vi + 5) (by omega)
      constructor
      · intro h0
        have h5 : 6 * vi + 5 ∉ I₀ := fun h ↦ h05 ⟨h0, h⟩
        have h4 : 6 * vi + 4 ∈ I₀ := p45.resolve_right h5
        have h3' : 6 * vi + 3 ∉ I₀ := fun h ↦ h34 ⟨h, h4⟩
        exact ⟨p23.resolve_right h3', h4⟩
      · intro h0
        have h1 : 6 * vi + 1 ∈ I₀ := p01.resolve_left h0
        have h2 : 6 * vi + 2 ∉ I₀ := fun h ↦ h12 ⟨h1, h⟩
        have h3' : 6 * vi + 3 ∈ I₀ := p23.resolve_left h2
        have h4 : 6 * vi + 4 ∉ I₀ := fun h ↦ h34 ⟨h3', h⟩
        exact ⟨h1, h3', p45.resolve_left h4⟩
    refine ⟨fun x ↦ decide (6 * φ.distinctVars.idxOf x ∈ I₀), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hcl_eq1 ci hci]; omega)
    rw [Finset.mem_filter] at hv
    set oi := v - 6 * φ.distinctVars.length
    have hoi : oi < (occurrences φ).length := by have := hIv v hv.1; omega
    have hv_eq : 6 * φ.distinctVars.length + oi = v := by omega
    have hgd : (occurrences φ).getD oi default = (occurrences φ)[oi] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoi]; rfl
    have hcl_eq : (occurrences φ)[oi].clause = ci := by rw [← hgd]; exact hv.2.2
    obtain ⟨_, hpos_lt, hlit_eq⟩ := mem_occurrences.mp (List.getElem_mem hoi)
    have hlit_mem : (occurrences φ)[oi].lit ∈ φ[ci] := by
      have hce : φ[(occurrences φ)[oi].clause] = φ[ci] := by congr 1
      rw [← hce, hlit_eq]
      exact List.getElem_mem hpos_lt
    set x := (occurrences φ)[oi].lit.1
    set b := (occurrences φ)[oi].lit.2
    set vi := φ.distinctVars.idxOf x
    set r := (((occurrences φ).take oi).filter fun o' ↦ decide (o'.lit.1 = x)).length
    have hvi : vi < φ.distinctVars.length :=
      List.idxOf_lt_length_of_mem (hocc_var _ (List.getElem_mem hoi))
    have hr : r < 3 := occ_rank_lt hcnt hoi
    have hconf_mem : (6 * vi + (if b then 2 * r + 1 else 2 * r), v) ∈ rawEdges φ := by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      unfold conflictEdges
      refine List.mem_map.mpr ⟨((occurrences φ)[oi], oi), getElem_mem_zipIdx hoi, ?_⟩
      simp [vi, r, x, b, hv_eq]
    have hnot_partner : 6 * vi + (if b then 2 * r + 1 else 2 * r) ∉ I₀ :=
      fun h ↦ hIe _ hconf_mem ⟨h, hv.1⟩
    rw [Clause.eval_eq_true_iff]
    refine ⟨(occurrences φ)[oi].lit, hlit_mem, ?_⟩
    cases hb : b
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hnot_partner
      have hnot0 : 6 * vi ∉ I₀ := by
        intro h0
        have ⟨h2, h4⟩ := (hcyc_parity vi hvi).1 h0
        interval_cases r <;> simp at hnot_partner <;> contradiction
      simp only [x, vi, hnot0, decide_false]
      exact hb.symm
    · simp only [hb, ↓reduceIte] at hnot_partner
      have h0 : 6 * vi ∈ I₀ := by
        by_contra hnot0
        have ⟨h1, h3, h5⟩ := (hcyc_parity vi hvi).2 hnot0
        interval_cases r <;> simp at hnot_partner <;> contradiction
      simp only [x, vi, h0, decide_true]
      exact hb.symm
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have hex_occ : ∀ ci : Fin φ.length,
        ∃ oi, ∃ (h : oi < (occurrences φ).length), ((occurrences φ)[oi]'h).clause = ci.1 ∧
          ((occurrences φ)[oi]'h).lit.eval σ = true := by
      intro ci
      have hc := (Clause.eval_eq_true_iff σ φ[ci]).mp (hσ φ[ci] (List.getElem_mem ci.2))
      obtain ⟨l, hl, hleval⟩ := hc
      obtain ⟨li, hli, rfl⟩ := List.getElem_of_mem hl
      have hmem : (⟨ci.1, li, φ[ci][li]⟩ : Occurrence ℕ) ∈ (occurrences φ) :=
        mem_occurrences.mpr ⟨ci.2, hli, rfl⟩
      obtain ⟨oi, hoi, hget⟩ := List.getElem_of_mem hmem
      exact ⟨oi, hoi, by rw [hget], by rw [hget, Literal.eval_eq_true_iff]; exact hleval⟩
    let chooseOcc (ci : Fin φ.length) : ℕ := (hex_occ ci).choose
    have hchoose_spec (ci : Fin φ.length) :
        ∃ (h : chooseOcc ci < (occurrences φ).length), ((occurrences φ)[chooseOcc ci]'h).clause =
          ci.1 ∧
          ((occurrences φ)[chooseOcc ci]'h).lit.eval σ = true :=
      (hex_occ ci).choose_spec
    let Icyc : Finset ℕ := (Finset.range φ.distinctVars.length).biUnion fun vi ↦
      if σ (φ.distinctVars.getD vi 0) then {6 * vi, 6 * vi + 2, 6 * vi + 4}
      else {6 * vi + 1, 6 * vi + 3, 6 * vi + 5}
    let Icl : Finset ℕ :=
      Finset.univ.image fun ci : Fin φ.length ↦ 6 * φ.distinctVars.length + chooseOcc ci
    refine ⟨Icyc ∪ Icl, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · obtain ⟨vi, hvi, hmem⟩ := Finset.mem_biUnion.mp h1
        rw [Finset.mem_range] at hvi
        split_ifs at hmem <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;>
          rcases hmem with rfl | rfl | rfl <;> omega
      · obtain ⟨ci, _, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hci_lt, _, _⟩ := hchoose_spec ci; omega
    · intro e he ⟨h1, h2⟩
      have hIcyc_lt : ∀ v ∈ Icyc, v < 6 * φ.distinctVars.length := by
        intro v hv
        obtain ⟨vi, hvi, hmem⟩ := Finset.mem_biUnion.mp hv
        rw [Finset.mem_range] at hvi
        split_ifs at hmem <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hmem <;>
          rcases hmem with rfl | rfl | rfl <;> omega
      have hIcl_ge : ∀ v ∈ Icl, 6 * φ.distinctVars.length ≤ v := by
        intro v hv; obtain ⟨ci, _, rfl⟩ := Finset.mem_image.mp hv; omega
      rcases List.mem_append.mp he with h12 | hcliq
      · rcases List.mem_append.mp h12 with hcyc | hconf
        · obtain ⟨vi, hvi, hmem⟩ := List.mem_flatMap.mp hcyc
          rw [List.mem_range] at hvi
          have h1c : e.1 ∈ Icyc := (Finset.mem_union.mp h1).resolve_right (fun h ↦ by
            have := hIcl_ge _ h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have h2c : e.2 ∈ Icyc := (Finset.mem_union.mp h2).resolve_right (fun h ↦ by
            have := hIcl_ge _ h
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hpar : ∀ v ∈ Icyc, (v % 2 = 0 ↔ σ (φ.distinctVars.getD (v / 6) 0) = true) := by
            intro v hv
            obtain ⟨u, _, hm⟩ := Finset.mem_biUnion.mp hv
            cases hσu : σ (φ.distinctVars.getD u 0)
            · simp only [hσu, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
                Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · rw [show (6 * u + 1) / 6 = u by omega, hσu]; simp; omega
              · rw [show (6 * u + 3) / 6 = u by omega, hσu]; simp; omega
              · rw [show (6 * u + 5) / 6 = u by omega, hσu]; simp; omega
            · simp only [hσu, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · rw [show (6 * u) / 6 = u by omega, hσu]; simp; omega
              · rw [show (6 * u + 2) / 6 = u by omega, hσu]; simp; omega
              · rw [show (6 * u + 4) / 6 = u by omega, hσu]; simp; omega
          have hpar_edge : ∀ a b, a ∈ Icyc → b ∈ Icyc → a / 6 = b / 6 → a % 2 ≠ b % 2 → False := by
            intro a b ha hb hd hne
            have h1 : a % 2 = 0 ↔ b % 2 = 0 := by rw [hpar a ha, hd, ← hpar b hb]
            by_cases ha0 : a % 2 = 0
            · have := h1.mp ha0; omega
            · have := mt h1.mpr ha0; omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hpar_edge _ _ h1c h2c (by omega) (by omega)
        · obtain ⟨⟨o, oi⟩, hp, rfl⟩ := List.mem_map.mp hconf
          dsimp only at h1 h2
          obtain ⟨hoi, ho_eq⟩ := mem_zipIdx_getElem hp
          have h2cl : 6 * φ.distinctVars.length + oi ∈ Icl :=
            (Finset.mem_union.mp h2).resolve_left (fun h ↦ by have := hIcyc_lt _ h; omega)
          obtain ⟨ci, _, hci_eq⟩ := Finset.mem_image.mp h2cl
          have hoi_eq : chooseOcc ci = oi := by omega
          have heval : o.lit.eval σ = true := by
            obtain ⟨_, _, hev⟩ := hchoose_spec ci
            simpa [hoi_eq, ho_eq] using hev
          set vi := φ.distinctVars.idxOf o.lit.1
          set r := (((occurrences φ).take oi).filter fun o' ↦ decide (o'.lit.1 = o.lit.1)).length
          have hvi : vi < φ.distinctVars.length :=
            List.idxOf_lt_length_of_mem (hocc_var o (ho_eq ▸ List.getElem_mem hoi))
          have hr : r < 3 := by dsimp only [r]; rw [← ho_eq]; exact occ_rank_lt hcnt hoi
          have h1c : 6 * vi + (if o.lit.2 then 2 * r + 1 else 2 * r) ∈ Icyc :=
            (Finset.mem_union.mp h1).resolve_right (fun h ↦ by
              have := hIcl_ge _ h; cases hb : o.lit.2 <;> simp [hb] at this <;> omega)
          obtain ⟨u, _, hm⟩ := Finset.mem_biUnion.mp h1c
          have hu_eq : u = vi := by
            split_ifs at hm <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;>
              rcases hm with h | h | h <;> omega
          subst hu_eq
          have hVget : φ.distinctVars.getD vi 0 = o.lit.1 := by
            rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hvi]; exact List.getElem_idxOf hvi
          rw [hVget] at hm
          cases hb : o.lit.2
          · have hσf : σ o.lit.1 = false := by simpa [Literal.eval, hb] using heval
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hσf, Finset.mem_insert,
              Finset.mem_singleton] at hm
            rcases hm with h | h | h <;> omega
          · have hσt : σ o.lit.1 = true := by simpa [Literal.eval, hb] using heval
            simp only [hb, ↓reduceIte, hσt, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h | h <;> omega
      · obtain ⟨⟨o₁, i₁⟩, hp₁, h1'⟩ := List.mem_flatMap.mp hcliq
        obtain ⟨⟨o₂, i₂⟩, hp₂, rfl⟩ := List.mem_map.mp h1'
        rw [List.mem_filter] at hp₂; simp only [decide_eq_true_eq] at hp₂
        have h1cl : 6 * φ.distinctVars.length + i₁ ∈ Icl :=
          (Finset.mem_union.mp h1).resolve_left (fun h ↦ by have := hIcyc_lt _ h; omega)
        have h2cl : 6 * φ.distinctVars.length + i₂ ∈ Icl :=
          (Finset.mem_union.mp h2).resolve_left (fun h ↦ by have := hIcyc_lt _ h; omega)
        obtain ⟨c₁, _, hc1⟩ := Finset.mem_image.mp h1cl
        obtain ⟨c₂, _, hc2⟩ := Finset.mem_image.mp h2cl
        have hi1_eq : chooseOcc c₁ = i₁ := by omega
        have hi2_eq : chooseOcc c₂ = i₂ := by omega
        obtain ⟨_, ho1_get⟩ := mem_zipIdx_getElem hp₁
        obtain ⟨_, ho2_get⟩ := mem_zipIdx_getElem hp₂.1
        obtain ⟨hc1_lt, hc1_cl, _⟩ := hchoose_spec c₁
        obtain ⟨hc2_lt, hc2_cl, _⟩ := hchoose_spec c₂
        have ho1 : (occurrences φ)[chooseOcc c₁]'hc1_lt = o₁ := by
          simpa [hi1_eq] using ho1_get
        have ho2 : (occurrences φ)[chooseOcc c₂]'hc2_lt = o₂ := by
          simpa [hi2_eq] using ho2_get
        have hce : c₁.1 = c₂.1 := by
          rw [← hc1_cl, ← hc2_cl, ho1, ho2, hp₂.2.2]
        have : c₁ = c₂ := Fin.ext hce
        subst this
        have hlt := hp₂.2.1; omega
    · have hdisj : Disjoint Icyc Icl := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        obtain ⟨vi, hvi, hm⟩ := Finset.mem_biUnion.mp h1
        rw [Finset.mem_range] at hvi
        obtain ⟨ci, _, rfl⟩ := Finset.mem_image.mp h2
        split_ifs at hm <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hm <;>
          rcases hm with h | h | h <;> omega
      have hcyc_card : Icyc.card = 3 * φ.distinctVars.length := by
        rw [Finset.card_biUnion]
        · have h3 : ∀ vi ∈ Finset.range φ.distinctVars.length,
              (if σ (φ.distinctVars.getD vi 0) then ({6*vi, 6*vi+2, 6*vi+4} : Finset ℕ)
               else {6*vi+1, 6*vi+3, 6*vi+5}).card = 3 := by
            intro vi _
            split_ifs <;> (rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton] <;> simp)
          rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        · intro u₁ _ u₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x h1 h2
          split_ifs at h1 h2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 <;>
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> omega
      have hcl_card : Icl.card = φ.length := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro c₁ c₂ heq
          dsimp only at heq
          have hco : chooseOcc c₁ = chooseOcc c₂ := by omega
          apply Fin.ext
          obtain ⟨hc1_lt, hc1_cl, _⟩ := hchoose_spec c₁
          obtain ⟨hc2_lt, hc2_cl, _⟩ := hchoose_spec c₂
          rw [← hc1_cl, ← hc2_cl]
          simp only [hco]
      rw [Finset.card_union_of_disjoint hdisj, hcyc_card, hcl_card]

private theorem k4_isCubic (t : ℕ) : (CubicGraphInstance.mk 4 k4Edges t).IsCubic := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · change k4Edges.Nodup
    decide
  · intro e he
    change e ∈ k4Edges at he
    unfold k4Edges at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    change e.1 < e.2 ∧ e.2 < 4
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · intro v hv
    change v < 4 at hv
    change CubicGraphInstance.edgeDegree k4Edges v = 3
    rw [CubicGraphInstance.edgeDegree_eq]
    interval_cases v <;> decide

private theorem k4Yes_mem : k4Yes ∈ CubicIndependentSet := by
  rw [mem_cubicIndependentSet_iff]
  refine ⟨k4_isCubic 1, {0}, ?_, by simp [k4Yes]⟩
  rw [CubicGraphInstance.isIndepSet_iff]
  refine ⟨by intro v hv; simp at hv; change v < 4; omega, ?_⟩
  intro e he ⟨h1, h2⟩
  simp only [k4Yes, k4Edges, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [Finset.mem_singleton] at h1 h2
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem k4No_notMem : k4No ∉ CubicIndependentSet := by
  rw [mem_cubicIndependentSet_iff]
  rintro ⟨_, I, hInd, hcard⟩
  rw [CubicGraphInstance.isIndepSet_iff] at hInd
  obtain ⟨hIv, hIe⟩ := hInd
  have hle1 : I.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have ha4 : a < 4 := hIv a ha
    have hb4 : b < 4 := hIv b hb
    by_contra hne
    have hmem : ∀ x y, x < y → y < 4 → (x, y) ∈ k4Edges := by
      intro x y hxy hy
      have hx4 : x < 4 := by omega
      interval_cases x <;> interval_cases y <;> simp [k4Edges]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hIe (a, b) (hmem a b hlt hb4) ⟨ha, hb⟩
    · exact hIe (b, a) (hmem b a hgt ha4) ⟨hb, ha⟩
  dsimp [k4No] at hcard
  omega

/-- Every image of `threeSATThreeToCubic` is a valid simple 3-regular graph with `≥ 4` vertices. -/
theorem threeSATThreeToCubic_isCubic (φ : CNF ℕ) : (threeSATThreeToCubic φ).IsCubic := by
  unfold threeSATThreeToCubic
  split_ifs with h1 h2
  · exact k4_isCubic 1
  · obtain ⟨hcl, hcnt⟩ := (isValidThreeSATThree_iff φ).mp h2
    obtain ⟨hnodup, hvalid, hdeg⟩ := rawEdges_props hcl hcnt
    have hne : φ ≠ [] := by simpa [List.isEmpty_iff] using h1
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hne
    have hc1 : 1 ≤ c.length := (hcl c hc).1
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c (List.ne_nil_of_length_pos (by omega))
    have hvar : l.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars]
      exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    have hnV : 1 ≤ φ.distinctVars.length := List.length_pos_of_mem hvar
    exact padToCubic_isCubic (by omega) hnodup hvalid hdeg
  · exact k4_isCubic 2

/-- Correctness of the reduction `threeSATThreeToCubic`. -/
theorem threeSATThreeToCubic_mem_iff (φ : CNF ℕ) :
    threeSATThreeToCubic φ ∈ CubicIndependentSet ↔ φ ∈ ThreeSATThree := by
  unfold threeSATThreeToCubic
  split_ifs with h1 h2
  · have hnil : φ = [] := List.isEmpty_iff.mp h1
    subst hnil
    simp only [k4Yes_mem, true_iff]
    refine ⟨by simp, by simp [CNF.vars], ⟨fun _ ↦ true, by simp⟩⟩
  · obtain ⟨hcl, hcnt⟩ := (isValidThreeSATThree_iff φ).mp h2
    obtain ⟨hnodup, hvalid, hdeg⟩ := rawEdges_props hcl hcnt
    have hne : φ ≠ [] := by simpa [List.isEmpty_iff] using h1
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil φ hne
    have hc1 : 1 ≤ c.length := (hcl c hc).1
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c (List.ne_nil_of_length_pos (by omega))
    have hvar : l.1 ∈ φ.distinctVars := by
      rw [CNF.mem_distinctVars]
      exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    have hnV : 1 ≤ φ.distinctVars.length := List.length_pos_of_mem hvar
    have hcub := padToCubic_isCubic (t₀ := 3 * φ.distinctVars.length + φ.length)
      (by omega) hnodup hvalid hdeg
    rw [mem_cubicIndependentSet_iff, and_iff_right hcub, padToCubic_indep_iff hvalid,
      rawEdges_indep_iff hcnt]
    exact ⟨fun hs ↦ ⟨fun c hc ↦ (hcl c hc).2, hcnt, hs⟩, fun h ↦ h.2.2⟩
  · simp only [k4No_notMem, false_iff]
    rintro ⟨hw, hcnt, hsat⟩
    apply h2
    rw [isValidThreeSATThree_iff]
    refine ⟨fun c hc ↦ ⟨?_, hw c hc⟩, hcnt⟩
    by_contra h0
    have hnil : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨σ, hσ⟩ := hsat
    have := (CNF.eval_eq_true_iff σ φ).mp hσ c hc
    simp [hnil] at this

/-! ### Polynomial-time computability of `threeSATThreeToCubic` -/

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_isValidThreeSATThree :
    ComputableInPolyTime isValidThreeSATThree encCNF encBool := by
  unfold isValidThreeSATThree
  have ule : ∀ {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ},
      ComputableInPolyTime f enc encUnary → ComputableInPolyTime g enc encUnary →
      ComputableInPolyTime (fun a ↦ decide (f a ≤ g a)) enc encBool := by
    intro α enc f g hf hg
    have hlt : ComputableInPolyTime (fun a ↦ decide (f a < g a + 1)) enc encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hf)
        (ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.unary_add' hg (ComputableInPolyTime.const 1)))
    convert hlt using 1; funext a; simp only [Nat.lt_succ_iff]
  have hcl_len : ComputableInPolyTime
      (fun p : Unit × Clause ℕ ↦ p.2.length)
      (encPair encUnit (encClause encNat)) encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encBool)).comp ComputableInPolyTime.id'.snd'
  have hcl_test : ComputableInPolyTime
      (fun p : Unit × Clause ℕ ↦ decide (1 ≤ p.2.length ∧ p.2.length ≤ 3))
      (encPair encUnit (encClause encNat)) encBool := by
    have h := ComputableInPolyTime.bool_and.comp
      ((ule (ComputableInPolyTime.const 1) hcl_len).pair
        (ule hcl_len (ComputableInPolyTime.const 3)))
    convert h using 1; funext p; simp
  have hall_cl : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (1 ≤ c.length ∧ c.length ≤ 3))
      encCNF encBool :=
    ComputableInPolyTime.allWith hcl_test (ComputableInPolyTime.const ()) ComputableInPolyTime.id'
  have hvar_cnt : ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ decide ((p.1.vars.filter fun w ↦ decide (w = p.2)).length ≤ 3))
      (encPair encCNF encNat) encBool := by
    have hvars : ComputableInPolyTime (fun p : CNF ℕ × ℕ ↦ p.1.vars)
        (encPair encCNF encNat) (encList encNat) :=
      (CNF.computableInPolyTime_vars encNat).comp ComputableInPolyTime.id'.fst'
    have hpred : ComputableInPolyTime (fun q : ℕ × ℕ ↦ decide (q.2 = q.1))
        (encPair encNat encNat) encBool :=
      ComputableInPolyTime.decide_eq' ComputableInPolyTime.id'.snd' ComputableInPolyTime.id'.fst'
    have hfilt := ComputableInPolyTime.filterWith hpred ComputableInPolyTime.id'.snd' hvars
    have hlen := (ComputableInPolyTime.length_list encNat).comp hfilt
    exact ule hlen (ComputableInPolyTime.const 3)
  have hall_v : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ φ.distinctVars.all fun v ↦
        decide ((φ.vars.filter fun w ↦ decide (w = v)).length ≤ 3))
      encCNF encBool :=
    ComputableInPolyTime.allWith hvar_cnt ComputableInPolyTime.id'
      (CNF.computableInPolyTime_distinctVars encNat)
  exact ComputableInPolyTime.bool_and.comp (hall_cl.pair hall_v)

attribute [local irreducible] ComputableInPolyTime in
private theorem computableInPolyTime_rawEdges :
    ComputableInPolyTime rawEdges encCNF (encList (encPair encUnary encUnary)) := by
  unfold rawEdges
  have hV : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have hnV : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hoccs : ComputableInPolyTime (occurrences (V := ℕ))
      encCNF (encList (encOccurrence encNat)) :=
    computableInPolyTime_occurrences encNat
  have hcyc : ComputableInPolyTime (fun φ : CNF ℕ ↦ cycleEdges φ.distinctVars.length)
      encCNF (encList (encPair encUnary encUnary)) := by
    unfold cycleEdges
    have hpair_add : ∀ a b : ℕ, ComputableInPolyTime
        (fun p : Unit × ℕ ↦ (6 * p.2 + a, 6 * p.2 + b))
        (encPair encUnit encUnary) (encPair encUnary encUnary) := fun a b ↦
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
          ComputableInPolyTime.id'.snd')
        (ComputableInPolyTime.const a)).pair
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
          ComputableInPolyTime.id'.snd')
        (ComputableInPolyTime.const b))
    have h6 : ComputableInPolyTime
        (fun p : Unit × ℕ ↦
          [(6 * p.2, 6 * p.2 + 1), (6 * p.2 + 1, 6 * p.2 + 2), (6 * p.2 + 2, 6 * p.2 + 3),
           (6 * p.2 + 3, 6 * p.2 + 4), (6 * p.2 + 4, 6 * p.2 + 5), (6 * p.2, 6 * p.2 + 5)])
        (encPair encUnit encUnary) (encList (encPair encUnary encUnary)) := by
      have hnil : ComputableInPolyTime (fun _ : Unit × ℕ ↦ ([] : List (ℕ × ℕ)))
          (encPair encUnit encUnary) (encList (encPair encUnary encUnary)) :=
        ComputableInPolyTime.const []
      have c := ComputableInPolyTime.cons (encPair encUnary encUnary)
      have e6 := c.comp ((hpair_add 0 5).pair hnil)
      have e5 := c.comp ((hpair_add 4 5).pair e6)
      have e4 := c.comp ((hpair_add 3 4).pair e5)
      have e3 := c.comp ((hpair_add 2 3).pair e4)
      have e2 := c.comp ((hpair_add 1 2).pair e3)
      have e1 := c.comp ((hpair_add 0 1).pair e2)
      convert e1 using 1; funext p; simp
    exact ComputableInPolyTime.flatMapWith h6 (ComputableInPolyTime.const ())
      (ComputableInPolyTime.range.comp hnV)
  have hconf : ComputableInPolyTime conflictEdges encCNF (encList (encPair encUnary encUnary)) := by
    unfold conflictEdges
    have hzip := (ComputableInPolyTime.zipIdx (encOccurrence encNat)).comp hoccs
    have hfn : ComputableInPolyTime
        (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦
          (6 * p.1.distinctVars.idxOf p.2.1.lit.1 +
            (if p.2.1.lit.2 then
              2 * (((occurrences p.1).take p.2.2).filter fun o' ↦
                decide (o'.lit.1 = p.2.1.lit.1)).length + 1
            else 2 * (((occurrences p.1).take p.2.2).filter fun o' ↦
                decide (o'.lit.1 = p.2.1.lit.1)).length),
            6 * p.1.distinctVars.length + p.2.2))
        (encPair encCNF (encPair (encOccurrence encNat) encUnary)) (encPair encUnary encUnary) := by
      have hlit : ComputableInPolyTime
          (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦ p.2.1.lit)
          (encPair encCNF (encPair (encOccurrence encNat) encUnary)) (encPair encNat encBool) := by
        have hocc_lit : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit)
            (encOccurrence encNat) (encPair encNat encBool) := by fun_prop
        exact hocc_lit.comp ComputableInPolyTime.id'.snd'.fst'
      have hvi : ComputableInPolyTime
          (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦ p.1.distinctVars.idxOf p.2.1.lit.1)
          (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encUnary :=
        ComputableInPolyTime.idxOfWithInput (hV.comp ComputableInPolyTime.id'.fst') hlit.fst'
      have htake : ComputableInPolyTime
          (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦ (occurrences p.1).take p.2.2)
          (encPair encCNF (encPair (encOccurrence encNat) encUnary))
          (encList (encOccurrence encNat)) :=
        ComputableInPolyTime.listTakeWithInput (hoccs.comp ComputableInPolyTime.id'.fst')
          ComputableInPolyTime.id'.snd'.snd'
      have hpred : ComputableInPolyTime
          (fun q : ℕ × Occurrence ℕ ↦ decide (q.2.lit.1 = q.1))
          (encPair encNat (encOccurrence encNat)) encBool := by
        have hocc_v : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.lit.1)
            (encOccurrence encNat) encNat := by fun_prop
        exact ComputableInPolyTime.decide_eq' (hocc_v.comp ComputableInPolyTime.id'.snd')
          ComputableInPolyTime.id'.fst'
      have hr : ComputableInPolyTime
          (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦
            (((occurrences p.1).take p.2.2).filter fun o' ↦
              decide (o'.lit.1 = p.2.1.lit.1)).length)
          (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encUnary :=
        (ComputableInPolyTime.length_list (encOccurrence encNat)).comp
          (ComputableInPolyTime.filterWith hpred hlit.fst' htake)
      have h2r := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hr
      have h2r1 := ComputableInPolyTime.unary_add' h2r (ComputableInPolyTime.const 1)
      have hoff := ComputableInPolyTime.ite' hlit.snd' h2r1 h2r
      have hfst := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hvi) hoff
      have hsnd : ComputableInPolyTime
          (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦ 6 * p.1.distinctVars.length + p.2.2)
          (encPair encCNF (encPair (encOccurrence encNat) encUnary)) encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
            (hnV.comp ComputableInPolyTime.id'.fst'))
          ComputableInPolyTime.id'.snd'.snd'
      exact hfst.pair hsnd
    exact ComputableInPolyTime.mapWith hfn ComputableInPolyTime.id' hzip
  have hcliq : ComputableInPolyTime cliqueEdges encCNF (encList (encPair encUnary encUnary)) := by
    unfold cliqueEdges
    have hzip := (ComputableInPolyTime.zipIdx (encOccurrence encNat)).comp hoccs
    have hinner : ComputableInPolyTime
        (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦
          (((occurrences p.1).zipIdx).filter fun q ↦
            decide (p.2.2 < q.2 ∧ p.2.1.clause = q.1.clause)).map fun q ↦
              (6 * p.1.distinctVars.length + p.2.2, 6 * p.1.distinctVars.length + q.2))
        (encPair encCNF (encPair (encOccurrence encNat) encUnary))
        (encList (encPair encUnary encUnary)) := by
      have hpred : ComputableInPolyTime
          (fun r : (Occurrence ℕ × ℕ) × (Occurrence ℕ × ℕ) ↦
            decide (r.1.2 < r.2.2 ∧ r.1.1.clause = r.2.1.clause))
          (encPair (encPair (encOccurrence encNat) encUnary)
            (encPair (encOccurrence encNat) encUnary)) encBool := by
        set encQ := encPair (encPair (encOccurrence encNat) encUnary)
          (encPair (encOccurrence encNat) encUnary)
        have hr12 : ComputableInPolyTime (fun r : (Occurrence ℕ × ℕ) × (Occurrence ℕ × ℕ) ↦ r.1.2)
            encQ encUnary := ComputableInPolyTime.id'.fst'.snd'
        have hr22 : ComputableInPolyTime (fun r : (Occurrence ℕ × ℕ) × (Occurrence ℕ × ℕ) ↦ r.2.2)
            encQ encUnary := ComputableInPolyTime.id'.snd'.snd'
        have hr11 : ComputableInPolyTime (fun r : (Occurrence ℕ × ℕ) × (Occurrence ℕ × ℕ) ↦ r.1.1)
            encQ (encOccurrence encNat) := ComputableInPolyTime.id'.fst'.fst'
        have hr21 : ComputableInPolyTime (fun r : (Occurrence ℕ × ℕ) × (Occurrence ℕ × ℕ) ↦ r.2.1)
            encQ (encOccurrence encNat) := ComputableInPolyTime.id'.snd'.fst'
        have hlt := ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp hr12)
          (ComputableInPolyTime.unary_to_binary.comp hr22)
        have hcl : ComputableInPolyTime (fun o : Occurrence ℕ ↦ o.clause)
            (encOccurrence encNat) encUnary := by fun_prop
        have heq := ComputableInPolyTime.decide_eq' (hcl.comp hr11) (hcl.comp hr21)
        have h := ComputableInPolyTime.bool_and.comp (hlt.pair heq)
        convert h using 1; funext r; simp
      have hfilt := ComputableInPolyTime.filterWith hpred ComputableInPolyTime.id'.snd'
        (hzip.comp ComputableInPolyTime.id'.fst')
      have hmapFn : ComputableInPolyTime
          (fun s : (ℕ × ℕ) × (Occurrence ℕ × ℕ) ↦ (s.1.1 + s.1.2, s.1.1 + s.2.2))
          (encPair (encPair encUnary encUnary) (encPair (encOccurrence encNat) encUnary))
          (encPair encUnary encUnary) :=
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst'.fst'
          ComputableInPolyTime.id'.fst'.snd').pair
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'.fst'.fst'
          ComputableInPolyTime.id'.snd'.snd')
      have hpar : ComputableInPolyTime
          (fun p : CNF ℕ × (Occurrence ℕ × ℕ) ↦ (6 * p.1.distinctVars.length, p.2.2))
          (encPair encCNF (encPair (encOccurrence encNat) encUnary)) (encPair encUnary encUnary) :=
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6)
          (hnV.comp ComputableInPolyTime.id'.fst')).pair ComputableInPolyTime.id'.snd'.snd'
      exact ComputableInPolyTime.mapWith hmapFn hpar hfilt
    exact ComputableInPolyTime.flatMapWith hinner ComputableInPolyTime.id' hzip
  have happ1 :=
    (ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp (hcyc.pair hconf)
  exact (ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp (happ1.pair hcliq)

attribute [local irreducible] ComputableInPolyTime in
theorem computableInPolyTime_threeSATThreeToCubic :
    ComputableInPolyTime threeSATThreeToCubic encCNF encCubicGraphInstance := by
  unfold threeSATThreeToCubic
  have hempty : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encClause encNat)
  have hnV : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.distinctVars.length) encCNF encUnary :=
    (ComputableInPolyTime.length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)
  have hnO : ComputableInPolyTime (fun φ : CNF ℕ ↦ (occurrences φ).length) encCNF encUnary :=
    (ComputableInPolyTime.length_list (encOccurrence encNat)).comp
      (computableInPolyTime_occurrences encNat)
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
    ComputableInPolyTime.length_list (encClause encNat)
  have hN₀ : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 6 * φ.distinctVars.length + (occurrences φ).length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 6) hnV) hnO
  have ht₀ : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ 3 * φ.distinctVars.length + φ.length) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hnV) hlen
  have hN₀E : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (6 * φ.distinctVars.length + (occurrences φ).length, rawEdges φ))
      encCNF (encPair encUnary (encList (encPair encUnary encUnary))) :=
    hN₀.pair computableInPolyTime_rawEdges
  have hpad := computableInPolyTime_padToCubic.comp (hN₀E.pair ht₀)
  have hinner := ComputableInPolyTime.ite' computableInPolyTime_isValidThreeSATThree
    hpad (ComputableInPolyTime.const k4No)
  exact ComputableInPolyTime.ite' hempty (ComputableInPolyTime.const k4Yes) hinner

/-- **NP-hardness of Maximum Independent Set on 3-regular graphs** (Alimonti & Kann 2000, cited
in `main.tex:699–701`), proved unconditionally under standard Lean axioms from
`Cslib.Complexity.ThreeSATThree_npHard`. -/
theorem cubicIndependentSet_npHard :
    NPHard encCubicGraphInstance CubicIndependentSet :=
  ThreeSATThree_npHard.trans
    ⟨threeSATThreeToCubic, computableInPolyTime_threeSATThreeToCubic,
      fun φ ↦ (threeSATThreeToCubic_mem_iff φ).symm⟩

end Papers.arxiv_2506_12998
