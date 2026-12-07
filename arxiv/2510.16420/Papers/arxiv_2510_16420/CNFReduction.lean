module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Husted Kjelstrøm, Andreas
   Pavlogiannis, Jaco van de Pol, "Exact Quantum Circuit Optimization is co-NQP-hard",
   arXiv:2510.16420v1, https://arxiv.org/abs/2510.16420. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16420.PureHTOFSynthesis
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reduction from Balanced CNF to Pure `{H, TOF}` Circuits

This module completes the pure `{H, TOF}` dirty-ancilla circuit synthesis:

1. **Deduplicated clause toggler (`clauseToggle`)**: toggles a target wire by `c.eval` when the
   polarity qubits `z₀ = z₁ = 1`, using only `TOF` gates and dirty ancillas.
2. **Flat balanced-binary-tree CNF toggler (`cnfToggleFlat`)**: combines all clauses of `φ` via
   the 4-TOF dirty-ancilla AND combinator, flattened over `List.range (p2 * p2)` (`p2 = 2^⌈log₂ m⌉`)
   for direct `ComputableInPolyTime` via `fun_prop`.
3. **Full reduction circuit (`reductionCircuitHTOF`)**: compiles
   `repairedSemanticCircuit (extPred φ)` into a polynomial-size pure `{H, TOF}` circuit on `W`
   qubits whose matrix equals `place (blockEmb 0 _) (repairedSemanticCircuit (extPred φ)).matrix`
   on ALL `2^W` basis states.
4. **Main reduction properties**:
   * `computableInPolyTime_reductionCircuitHTOF`
   * `reductionCircuitHTOF_isIdentity_of_balanced`
   * `reductionCircuitHTOF_resources_of_not_balanced`
-/

public section

namespace Papers.arxiv_2510_16420

open Cslib.Complexity Cslib.Logic.PL Cslib.Quantum Finset Matrix Turing.MultiTapeTM
open scoped BigOperators

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Clause deduplication and pure-`TOF` clause toggler -/

/-- Test whether a clause contains a complementary pair `(v, true)` and `(v, false)`. -/
@[expose] def isTautClause (c : Clause ℕ) : Bool :=
  c.any fun l => c.any fun l' => (l.1 == l'.1) && (l.2 != l'.2)

/-- Keep only the first occurrence of each variable in a clause. -/
@[expose] def dedupClause (c : Clause ℕ) : Clause ℕ :=
  ((List.range c.length).filter fun i =>
    (c.map Prod.fst).idxOf (c.getD i (0, false)).1 == i).map fun i => c.getD i (0, false)

private theorem idxOf_inj_of_mem {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a = l.idxOf b) : a = b := by
  have ha' := List.getElem_idxOf (xs := l) (x := a) (List.idxOf_lt_length_iff.mpr ha)
  have hb' := List.getElem_idxOf (xs := l) (x := b) (List.idxOf_lt_length_iff.mpr hb)
  rw [← ha', ← hb']
  congr 1

theorem isTautClause_true_eval {c : Clause ℕ} (h : isTautClause c = true) (σ : ℕ → Bool) :
    c.eval σ = true := by
  simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨l, hl, l', hl', hv, hb⟩ := h
  rw [Clause.eval_eq_true_iff]
  cases hl2 : l.2 <;> cases hl'2 : l'.2
  · exact absurd (hl2.trans hl'2.symm) hb
  · by_cases hσ : σ l.1 = true
    · exact ⟨l', hl', by simp [← hv, hl'2, hσ]⟩
    · exact ⟨l, hl, by simp [hl2, Bool.eq_false_iff.mpr hσ]⟩
  · by_cases hσ : σ l.1 = true
    · exact ⟨l, hl, by simp [hl2, hσ]⟩
    · exact ⟨l', hl', by simp [← hv, hl'2, Bool.eq_false_iff.mpr hσ]⟩
  · exact absurd (hl2.trans hl'2.symm) hb

theorem dedupClause_subset {c : Clause ℕ} {l : Literal ℕ} (hl : l ∈ dedupClause c) : l ∈ c := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  rw [List.mem_filter, List.mem_range] at hi
  rw [list_getD_eq_getElem _ _ hi.1]
  exact List.getElem_mem hi.1

theorem dedupClause_nodup_vars (c : Clause ℕ) : ((dedupClause c).map Prod.fst).Nodup := by
  rw [dedupClause, List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj hEq
  rw [List.mem_filter, List.mem_range, beq_iff_eq] at hi hj
  simp only [Function.comp_apply] at hEq
  rw [← hi.2, hEq, hj.2]

theorem dedupClause_eval {c : Clause ℕ} (hnt : isTautClause c = false) (σ : ℕ → Bool) :
    (dedupClause c).eval σ = c.eval σ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hev⟩
    exact ⟨l, dedupClause_subset hl, hev⟩
  · rintro ⟨l, hl, hev⟩
    have hv : l.1 ∈ c.map Prod.fst := List.mem_map.mpr ⟨l, hl, rfl⟩
    let i := (c.map Prod.fst).idxOf l.1
    have hi_lt : i < c.length := by
      have := List.idxOf_lt_length_iff.mpr hv
      simpa using this
    have hi_var : (c.getD i (0, false)).1 = l.1 := by
      rw [list_getD_eq_getElem _ _ hi_lt]
      have hget := List.getElem_idxOf (xs := c.map Prod.fst) (x := l.1)
        (by rw [List.length_map]; exact hi_lt)
      simpa only [List.getElem_map] using hget
    have hi_mem : c.getD i (0, false) ∈ c := by
      rw [list_getD_eq_getElem _ _ hi_lt]; exact List.getElem_mem hi_lt
    have hi_pol : (c.getD i (0, false)).2 = l.2 := by
      by_contra hne
      have htaut : isTautClause c = true := by
        simp only [isTautClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
        exact ⟨c.getD i (0, false), hi_mem, l, hl, hi_var, hne⟩
      rw [htaut] at hnt
      exact Bool.false_ne_true hnt.symm
    refine ⟨c.getD i (0, false), ?_, ?_⟩
    · refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi_lt, ?_⟩, rfl⟩
      rw [hi_var]
      simp [i]
    · have hEq : c.getD i (0, false) = l := Prod.ext hi_var hi_pol
      rwa [hEq]

/-- Pure-`TOF` clause toggler: when polarity bits `o` and `o + 1` are `true`, toggles wire `t` by
`c.eval` on the first-occurrence wires `o + 6 + φ.vars.idxOf v`, restoring all other wires. -/
@[expose] def clauseToggle (φ : CNF ℕ) (o : ℕ) (mcxAnc : List ℕ) (c : Clause ℕ) (t : ℕ) :
    List HTOFGate :=
  if isTautClause c then
    [HTOFGate.tof o (o + 1) t]
  else
    let dc := dedupClause c
    if dc.length = 0 then
      []
    else if dc.length = 1 then
      let l := dc.getD 0 (0, false)
      let w := o + 6 + φ.vars.idxOf l.1
      if l.2 then [HTOFGate.tof o w t] else [HTOFGate.tof o w t, HTOFGate.tof o (o + 1) t]
    else
      let flips := (dc.filter (·.2)).map fun l =>
        HTOFGate.tof o (o + 1) (o + 6 + φ.vars.idxOf l.1)
      let ws := dc.map fun l => o + 6 + φ.vars.idxOf l.1
      flips ++ mcxDirty ws t mcxAnc ++ flips ++ [HTOFGate.tof o (o + 1) t]

private theorem dedupClause_ws_props {W o t : ℕ} {φ : CNF ℕ} {mcxAnc : List ℕ} {c : Clause ℕ}
    (hc : c ∈ φ) (ht_ge : o + 6 + φ.vars.length ≤ t)
    (hanc_nd : mcxAnc.Nodup)
    (hanc_range : ∀ a ∈ mcxAnc, o + 6 + φ.vars.length ≤ a ∧ a ≠ t ∧ a < W) :
    let ws := (dedupClause c).map fun l => o + 6 + φ.vars.idxOf l.1
    ws.Nodup ∧ (∀ w ∈ ws, o + 6 ≤ w ∧ w < o + 6 + φ.vars.length) ∧
      ws.length ≤ φ.vars.length ∧ (ws ++ [t] ++ mcxAnc.take (ws.length - 2)).Nodup := by
  intro ws
  have hidx_lt : ∀ l ∈ dedupClause c, φ.vars.idxOf l.1 < φ.vars.length := fun l hl =>
    List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, dedupClause_subset hl⟩)
  have hws_nd : ws.Nodup := by
    have hnd_vars := dedupClause_nodup_vars c
    rw [show ws = ((dedupClause c).map Prod.fst).map (fun v => o + 6 + φ.vars.idxOf v) by
      simp [ws, List.map_map, Function.comp_def]]
    refine List.Nodup.map_on ?_ hnd_vars
    intro v₁ hv₁ v₂ hv₂ hEq
    obtain ⟨l₁, hl₁, rfl⟩ := List.mem_map.mp hv₁
    obtain ⟨l₂, hl₂, rfl⟩ := List.mem_map.mp hv₂
    have hv1 : l₁.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l₁.2, dedupClause_subset hl₁⟩
    have hv2 : l₂.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l₂.2, dedupClause_subset hl₂⟩
    exact idxOf_inj_of_mem hv1 hv2 (by omega)
  have hws_lt : ∀ w ∈ ws, o + 6 ≤ w ∧ w < o + 6 + φ.vars.length := fun w hw => by
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
    have := hidx_lt l hl; omega
  have hws_le_n : ws.length ≤ φ.vars.length := by
    have hsub : ws.toFinset ⊆ (Finset.range φ.vars.length).image (o + 6 + ·) := fun w hw => by
      have := hws_lt w (List.mem_toFinset.mp hw)
      exact Finset.mem_image.mpr ⟨w - (o + 6), Finset.mem_range.mpr (by omega), by omega⟩
    calc ws.length = ws.toFinset.card := (List.toFinset_card_of_nodup hws_nd).symm
      _ ≤ ((Finset.range φ.vars.length).image (o + 6 + ·)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range φ.vars.length).card := Finset.card_image_le
      _ = φ.vars.length := Finset.card_range _
  have hnd_all : (ws ++ [t] ++ mcxAnc.take (ws.length - 2)).Nodup := by
    have h1 : (ws ++ [t]).Nodup :=
      List.nodup_append.mpr ⟨hws_nd, List.nodup_singleton _, fun w hw b hb => by
        obtain rfl := List.mem_singleton.mp hb
        have := hws_lt w hw; omega⟩
    refine List.nodup_append.mpr ⟨h1, hanc_nd.sublist (List.take_sublist _ _),
      fun a ha b hb => ?_⟩
    have hb' := hanc_range b (List.mem_of_mem_take hb)
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · have := hws_lt a ha; omega
    · exact hb'.2.1.symm
  exact ⟨hws_nd, hws_lt, hws_le_n, hnd_all⟩

/-- Every gate in `clauseToggle` is a well-formed `TOF` whose target is neither `o` nor `o + 1`. -/
theorem clauseToggle_wf {W o t : ℕ} {φ : CNF ℕ} {mcxAnc : List ℕ} {c : Clause ℕ}
    (hc : c ∈ φ) (hvar_lt : o + 6 + φ.vars.length < W) (ht_ge : o + 6 + φ.vars.length ≤ t)
    (ht_lt : t < W) (hanc_len : φ.vars.length ≤ mcxAnc.length) (hanc_nd : mcxAnc.Nodup)
    (hanc_range : ∀ a ∈ mcxAnc, o + 6 + φ.vars.length ≤ a ∧ a ≠ t ∧ a < W) :
    ∀ g ∈ clauseToggle φ o mcxAnc c t,
      g.WellFormed W ∧ ∃ c₁ c₂ tgt, g = HTOFGate.tof c₁ c₂ tgt ∧ tgt ≠ o ∧ tgt ≠ o + 1 := by
  have hidx_lt : ∀ l ∈ dedupClause c, φ.vars.idxOf l.1 < φ.vars.length := fun l hl => by
    have hlc : l ∈ c := dedupClause_subset hl
    exact List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hlc⟩)
  unfold clauseToggle
  by_cases htaut : isTautClause c = true
  · simp only [htaut, ↓reduceIte]
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨⟨by omega, by omega, ht_lt, by omega, by omega, by omega⟩, _, _, _, rfl,
      by omega, by omega⟩
  have hnt : isTautClause c = false := Bool.eq_false_iff.mpr htaut
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  set dc := dedupClause c
  by_cases hlen0 : dc.length = 0
  · simp only [hlen0, ↓reduceIte]; intro g hg; simp at hg
  simp only [hlen0, ↓reduceIte]
  by_cases hlen1 : dc.length = 1
  · simp only [hlen1, ↓reduceIte]
    set l := dc.getD 0 (0, false)
    have hl_mem : l ∈ dc := by
      change dc.getD 0 (0, false) ∈ dc
      rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have hw_lt : φ.vars.idxOf l.1 < φ.vars.length := hidx_lt l hl_mem
    split_ifs
    · intro g hg
      obtain rfl := List.mem_singleton.mp hg
      exact ⟨⟨by omega, by omega, ht_lt, by omega, by omega, by omega⟩, _, _, _, rfl,
        by omega, by omega⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact ⟨⟨by omega, by omega, ht_lt, by omega, by omega, by omega⟩, _, _, _, rfl,
          by omega, by omega⟩
      · exact ⟨⟨by omega, by omega, ht_lt, by omega, by omega, by omega⟩, _, _, _, rfl,
          by omega, by omega⟩
  simp only [hlen1, ↓reduceIte]
  set ws := dc.map fun l => o + 6 + φ.vars.idxOf l.1
  have hws_len : 2 ≤ ws.length := by simp [ws]; omega
  obtain ⟨hws_nd, hws_lt, (hws_le_n : ws.length ≤ φ.vars.length), hnd_all⟩ :=
    dedupClause_ws_props hc ht_ge hanc_nd hanc_range
  have hmcx := mcxDirty_wellFormed_and_tof hws_len (by omega) hnd_all
    (fun w hw => by have := hws_lt w hw; omega) ht_lt
    (fun a ha => (hanc_range a (List.mem_of_mem_take ha)).2.2)
  intro g hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hg | hg) | hg) | rfl
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
    have := hidx_lt l (List.mem_of_mem_filter hl)
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, _, _, _, rfl,
      by omega, by omega⟩
  · obtain ⟨hwf, c₁, c₂, tgt, rfl⟩ := hmcx g hg
    have htgt_ne : tgt ≠ o ∧ tgt ≠ o + 1 := by
      have hmem_t : tgt = t ∨ tgt ∈ mcxAnc.take (ws.length - 2) := by
        rw [mcxDirty_def] at hg
        split_ifs at hg with h2 h3
        · left; obtain hEq := List.mem_singleton.mp hg; cases hEq; rfl
        · simp only [vHalf_def, vDown_def, List.mem_append, List.mem_reverse, List.mem_singleton,
            List.mem_map, List.mem_range] at hg
          rcases hg with ((((hEq | ((⟨j, hj, hEq⟩ | hEq) | ⟨j, hj, hEq⟩)) | hEq) |
            ((⟨j, hj, hEq⟩ | hEq) | ⟨j, hj, hEq⟩)))
          · cases hEq; exact Or.inl rfl
          · cases hEq; right
            rw [list_getD_eq_getElem _ _ (by omega)]
            have : mcxAnc[j + 1]'(by omega) =
                (mcxAnc.take (ws.length - 2))[j + 1]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          · cases hEq; right
            rw [list_getD_eq_getElem _ _ (by omega)]
            have : mcxAnc[0]'(by omega) =
                (mcxAnc.take (ws.length - 2))[0]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          · cases hEq; right
            rw [list_getD_eq_getElem _ _ (by omega)]
            have : mcxAnc[j + 1]'(by omega) =
                (mcxAnc.take (ws.length - 2))[j + 1]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          · cases hEq; exact Or.inl rfl
          · cases hEq; right
            rw [list_getD_eq_getElem _ _ (by omega)]
            have : mcxAnc[j + 1]'(by omega) =
                (mcxAnc.take (ws.length - 2))[j + 1]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          · cases hEq; right
            rw [list_getD_eq_getElem _ _ (by omega)]
            have : mcxAnc[0]'(by omega) =
                (mcxAnc.take (ws.length - 2))[0]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
          · cases hEq; right
            rw [list_getD_eq_getElem _ _ (by omega)]
            have : mcxAnc[j + 1]'(by omega) =
                (mcxAnc.take (ws.length - 2))[j + 1]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
        · simp at hg
      rcases hmem_t with rfl | hm
      · omega
      · have := (hanc_range tgt (List.mem_of_mem_take hm)).1; omega
    exact ⟨hwf, c₁, c₂, tgt, rfl, htgt_ne.1, htgt_ne.2⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
    have := hidx_lt l (List.mem_of_mem_filter hl)
    exact ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, _, _, _, rfl,
      by omega, by omega⟩
  · exact ⟨⟨by omega, by omega, ht_lt, by omega, by omega, by omega⟩, _, _, _, rfl,
      by omega, by omega⟩

/-- Exact classical action of `clauseToggle` when `z₀ = z₁ = true`. -/
theorem readBit_classicalRun_clauseToggle {W o t : ℕ} {φ : CNF ℕ} {mcxAnc : List ℕ} {c : Clause ℕ}
    (hc : c ∈ φ) (ht_ge : o + 6 + φ.vars.length ≤ t) (ht_lt : t < W)
    (hanc_len : φ.vars.length ≤ mcxAnc.length) (hanc_nd : mcxAnc.Nodup)
    (hanc_range : ∀ a ∈ mcxAnc, o + 6 + φ.vars.length ≤ a ∧ a ≠ t ∧ a < W)
    (X : Fin W → Bool) (hz0 : readBit X o = true) (hz1 : readBit X (o + 1) = true) (q : ℕ) :
    readBit (GateCode.classicalRun ((clauseToggle φ o mcxAnc c t).map HTOFGate.toGateCode) X) q =
      if q = t then
        readBit X t ^^ c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v))
      else readBit X q := by
  have hidx_lt : ∀ l ∈ dedupClause c, φ.vars.idxOf l.1 < φ.vars.length := fun l hl =>
    List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, dedupClause_subset hl⟩)
  unfold clauseToggle
  by_cases htaut : isTautClause c = true
  · simp only [htaut, ↓reduceIte]
    rw [isTautClause_true_eval htaut]
    rw [List.map_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep]
    simp only [HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
      List.all_nil, hz0, hz1, Bool.and_true, ht_lt, and_true]
    by_cases hqt : q = t <;> simp [hqt]
  have hnt : isTautClause c = false := Bool.eq_false_iff.mpr htaut
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  set dc := dedupClause c
  by_cases hlen0 : dc.length = 0
  · simp only [hlen0, ↓reduceIte]
    have hdc_nil : dc = [] := List.eq_nil_of_length_eq_zero hlen0
    have hev : c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v)) = false := by
      rw [← dedupClause_eval hnt]
      change dc.eval _ = false
      rw [hdc_nil]; rfl
    by_cases hqt : q = t <;> simp [hqt, hev]
  simp only [hlen0, ↓reduceIte]
  by_cases hlen1 : dc.length = 1
  · simp only [hlen1, ↓reduceIte]
    set l := dc.getD 0 (0, false)
    have hdc_eq : dc = [l] := by
      refine List.ext_getElem (by simp [hlen1]) fun i hi1 hi2 => ?_
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_singleton, l]
      rw [list_getD_eq_getElem _ _ (by omega)]
    have hev : c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v)) =
        if l.2 then readBit X (o + 6 + φ.vars.idxOf l.1)
        else !readBit X (o + 6 + φ.vars.idxOf l.1) := by
      rw [← dedupClause_eval hnt]
      change dc.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v)) = _
      rw [hdc_eq]
      cases hl2 : l.2 <;> simp [Clause.eval, Literal.eval, hl2]
    rw [hev]
    cases hl2 : l.2
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
        HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, ht_lt, and_true]
      have ho_ne : o ≠ t := by omega
      have ho1_ne : o + 1 ≠ t := by omega
      by_cases hqt : q = t
      · subst hqt
        simp only [↓reduceIte, ho_ne, ho1_ne, decide_true, decide_false, Bool.false_and,
          Bool.true_and, Bool.xor_false, hz0, hz1]
        cases readBit X q <;> cases readBit X (o + 6 + φ.vars.idxOf l.1) <;> rfl
      · simp [hqt]
    · simp only [↓reduceIte, List.map_singleton, GateCode.classicalRun_cons,
        GateCode.classicalRun_nil, GateCode.readBit_classicalStep, HTOFGate.toGateCode_tof,
        GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        hz0, ht_lt, and_true]
      by_cases hqt : q = t <;> simp [hqt]
  simp only [hlen1, ↓reduceIte]
  set ws := dc.map fun l => o + 6 + φ.vars.idxOf l.1
  set flips := (dc.filter (·.2)).map fun l => HTOFGate.tof o (o + 1) (o + 6 + φ.vars.idxOf l.1)
  have hws_len : 2 ≤ ws.length := by simp [ws]; omega
  obtain ⟨hws_nd, hws_lt, (hws_le_n : ws.length ≤ φ.vars.length), hnd_all⟩ :=
    dedupClause_ws_props hc ht_ge hanc_nd hanc_range
  set posWs := (dc.filter (·.2)).map fun l => o + 6 + φ.vars.idxOf l.1
  have hpos_nd : posWs.Nodup := by
    have hsub : posWs.Sublist ws := (List.filter_sublist).map _
    exact hws_nd.sublist hsub
  have hflips_eq : flips.map HTOFGate.toGateCode =
      posWs.map fun w => ((false, w, [o, o + 1]) : GateCode) := by
    simp [flips, posWs, List.map_map, Function.comp_def, HTOFGate.toGateCode_tof]
  have hflips_run : ∀ (Z : Fin W → Bool), readBit Z o = true → readBit Z (o + 1) = true →
      ∀ r : ℕ, readBit (GateCode.classicalRun (flips.map HTOFGate.toGateCode) Z) r =
        (readBit Z r ^^ decide (r ∈ posWs)) := by
    intro Z hZo hZo1 r
    rw [hflips_eq]
    have hpos_lt : ∀ w ∈ posWs, o + 6 ≤ w ∧ w < W := fun w hw => by
      have hw' : w ∈ ws := ((List.filter_sublist).map _).subset hw
      have := hws_lt w hw'
      omega
    by_cases hr : r ∈ posWs
    · have hrun := GateCode.readBit_classicalRun_of_mem
        (gs := posWs.map fun w => ((false, w, [o, o + 1]) : GateCode))
        (fun g hg => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg; exact (hpos_lt w hw).2)
        (by simpa [List.map_map, Function.comp_def] using hpos_nd)
        (fun g hg g' hg' => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
          obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hg'
          simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons,
            List.not_mem_nil, or_false]
          have := (hpos_lt w hw).1; omega)
        Z (List.mem_map_of_mem hr)
      simpa [hr, hZo, hZo1] using hrun
    · rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg hEq => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg
        exact hr (hEq ▸ hw)) Z]
      simp [hr]
  rw [List.map_append, List.map_append, List.map_append, List.map_singleton,
    GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_append]
  set X1 := GateCode.classicalRun (flips.map HTOFGate.toGateCode) X
  set X2 := GateCode.classicalRun ((mcxDirty ws t mcxAnc).map HTOFGate.toGateCode) X1
  set X3 := GateCode.classicalRun (flips.map HTOFGate.toGateCode) X2
  have hX1 (r : ℕ) : readBit X1 r = (readBit X r ^^ decide (r ∈ posWs)) :=
    hflips_run X hz0 hz1 r
  have ho_not_pos : o ∉ posWs := fun hm => by
    have := hws_lt o (((List.filter_sublist).map _).subset hm); omega
  have ho1_not_pos : o + 1 ∉ posWs := fun hm => by
    have := hws_lt (o + 1) (((List.filter_sublist).map _).subset hm); omega
  have ht_not_pos : t ∉ posWs := fun hm => by
    have := hws_lt t (((List.filter_sublist).map _).subset hm); omega
  have hX2 (r : ℕ) : readBit X2 r =
      if r = t then readBit X1 t ^^ ws.all (readBit X1) else readBit X1 r :=
    readBit_classicalRun_mcxDirty hws_len (by omega) hnd_all
      (fun w hw => by have := hws_lt w hw; omega) ht_lt
      (fun a ha => (hanc_range a (List.mem_of_mem_take ha)).2.2) X1 r
  have hX2_o : readBit X2 o = true := by
    rw [hX2]; simp [show o ≠ t by omega, hX1, ho_not_pos, hz0]
  have hX2_o1 : readBit X2 (o + 1) = true := by
    rw [hX2]; simp [show o + 1 ≠ t by omega, hX1, ho1_not_pos, hz1]
  have hX3 (r : ℕ) : readBit X3 r = (readBit X2 r ^^ decide (r ∈ posWs)) :=
    hflips_run X2 hX2_o hX2_o1 r
  have hX3_o : readBit X3 o = true := by rw [hX3]; simp [ho_not_pos, hX2_o]
  have hX3_o1 : readBit X3 (o + 1) = true := by rw [hX3]; simp [ho1_not_pos, hX2_o1]
  rw [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep]
  simp only [HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
    List.all_nil, Bool.and_true, hX3_o, hX3_o1, ht_lt, and_true]
  by_cases hqt : q = t
  · subst hqt
    simp only [↓reduceIte, hX3, ht_not_pos, decide_false, Bool.xor_false, hX2, hX1]
    have hmem_pos_iff : ∀ l ∈ dc, (o + 6 + φ.vars.idxOf l.1) ∈ posWs ↔ l.2 = true := by
      intro l hl
      simp only [posWs, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨l', ⟨hl', hl'2⟩, hEq⟩
        have hv1 : l'.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l'.2, dedupClause_subset hl'⟩
        have hv2 : l.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, dedupClause_subset hl⟩
        have hveq : l'.1 = l.1 := idxOf_inj_of_mem hv1 hv2 (by omega)
        have hl_eq : l' = l := by
          have hnd_v := dedupClause_nodup_vars c
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
          have hget : (dc.map Prod.fst)[i]'(by simp only [List.length_map]; exact hi) =
              (dc.map Prod.fst)[j]'(by simp only [List.length_map]; exact hj) := by
            simpa using hveq
          have hij := (List.Nodup.getElem_inj_iff hnd_v).mp hget
          subst hij; rfl
        rwa [← hl_eq]
      · intro hl2; exact ⟨l, ⟨hl, hl2⟩, rfl⟩
    have hdeMorgan : (!(ws.all (readBit X1))) =
        c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v)) := by
      rw [← dedupClause_eval hnt, Bool.eq_iff_iff, Bool.not_eq_true', List.all_eq_false,
        Clause.eval_eq_true_iff]
      constructor
      · rintro ⟨w, hw, hXw⟩
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
        refine ⟨l, hl, ?_⟩
        rw [hX1] at hXw
        have hmem_pos := hmem_pos_iff l hl
        cases hl2 : l.2
        · simp only [hl2, Bool.false_eq_true, iff_false] at hmem_pos
          simp [hmem_pos] at hXw
          simp [hXw]
        · simp only [hl2, iff_true] at hmem_pos
          simp [hmem_pos] at hXw
          simp [hXw]
      · rintro ⟨l, hl, hev⟩
        refine ⟨o + 6 + φ.vars.idxOf l.1, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
        rw [hX1]
        have hmem_pos := hmem_pos_iff l hl
        cases hl2 : l.2
        · simp only [hl2, Bool.false_eq_true, iff_false] at hmem_pos
          simp [hl2] at hev
          simp [hmem_pos, hev]
        · simp only [hl2, iff_true] at hmem_pos
          simp [hl2] at hev
          simp [hmem_pos, hev]
    rw [← hdeMorgan]
    cases readBit X q <;> cases ws.all (readBit X1) <;> simp
  · simp only [hqt, ↓reduceIte, decide_false, Bool.xor_false, hX3, hX2, hX1,
      Bool.xor_assoc, Bool.xor_self]

/-- The exact Boolean bit toggled onto `t` by `clauseToggle φ o mcxAnc c t` on an arbitrary basis
state `X` (regardless of `z₀, z₁`). Depends only on wires `< o + 6 + φ.vars.length`. -/
@[expose] def clauseToggleVal {W : ℕ} (φ : CNF ℕ) (o : ℕ) (c : Clause ℕ) (X : Fin W → Bool) :
    Bool :=
  if isTautClause c then
    readBit X o && readBit X (o + 1)
  else
    let dc := dedupClause c
    if dc.length = 0 then false
    else if dc.length = 1 then
      let l := dc.getD 0 (0, false)
      let w := o + 6 + φ.vars.idxOf l.1
      if l.2 then readBit X o && readBit X w
      else (readBit X o && readBit X w) ^^ (readBit X o && readBit X (o + 1))
    else
      if readBit X o && readBit X (o + 1) then
        c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v))
      else
        (dc.map fun l => o + 6 + φ.vars.idxOf l.1).all (readBit X)

theorem clauseToggleVal_of_top {W : ℕ} {φ : CNF ℕ} {o : ℕ} {c : Clause ℕ} {X : Fin W → Bool}
    (hz0 : readBit X o = true) (hz1 : readBit X (o + 1) = true) :
    clauseToggleVal φ o c X = c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v)) := by
  unfold clauseToggleVal
  by_cases htaut : isTautClause c = true
  · simp only [htaut, ↓reduceIte]
    rw [isTautClause_true_eval htaut, hz0, hz1]; rfl
  have hnt : isTautClause c = false := Bool.eq_false_iff.mpr htaut
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  set dc := dedupClause c
  by_cases hlen0 : dc.length = 0
  · simp only [hlen0, ↓reduceIte]
    rw [← dedupClause_eval hnt]
    change false = dc.eval _
    rw [List.eq_nil_of_length_eq_zero hlen0]; rfl
  simp only [hlen0, ↓reduceIte]
  by_cases hlen1 : dc.length = 1
  · simp only [hlen1, ↓reduceIte]
    set l := dc.getD 0 (0, false)
    have hdc_eq : dc = [l] := by
      refine List.ext_getElem (by simp [hlen1]) fun i hi1 _ => ?_
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_singleton, l]
      rw [list_getD_eq_getElem _ _ (by omega)]
    rw [← dedupClause_eval hnt]
    change _ = dc.eval _
    rw [hdc_eq]
    cases hl2 : l.2 <;> simp [Clause.eval, Literal.eval, hl2, hz0, hz1]
  simp only [hlen1, ↓reduceIte, hz0, hz1, Bool.and_self]

theorem clauseToggleVal_congr {W : ℕ} {φ : CNF ℕ} {o : ℕ} {c : Clause ℕ} (hc : c ∈ φ)
    {X Y : Fin W → Bool} (hagree : ∀ q < o + 6 + φ.vars.length, readBit Y q = readBit X q) :
    clauseToggleVal φ o c Y = clauseToggleVal φ o c X := by
  have hidx_lt : ∀ l ∈ c, φ.vars.idxOf l.1 < φ.vars.length := fun l hl =>
    List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩)
  unfold clauseToggleVal
  cases htaut : isTautClause c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hlen : (dedupClause c).length with _ | n
    · simp only [↓reduceIte]
    · rcases n with _ | k
      · simp only [↓reduceIte]
        have hl_mem : (dedupClause c).getD 0 (0, false) ∈ c := dedupClause_subset (by
          rw [list_getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
        have hw := hidx_lt _ hl_mem
        rw [hagree o (by omega), hagree (o + 1) (by omega),
          hagree (o + 6 + φ.vars.idxOf ((dedupClause c).getD 0 (0, false)).1) (by omega)]
      · simp only [Nat.add_eq_zero_iff, and_false, Nat.reduceEqDiff, ↓reduceIte]
        rw [hagree o (by omega), hagree (o + 1) (by omega)]
        split_ifs
        · rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
          constructor <;> rintro ⟨l, hl, hev⟩ <;> refine ⟨l, hl, ?_⟩
          · simpa [hagree (o + 6 + φ.vars.idxOf l.1) (by have := hidx_lt l hl; omega)] using hev
          · simpa [hagree (o + 6 + φ.vars.idxOf l.1) (by have := hidx_lt l hl; omega)] using hev
        · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
          refine forall₂_congr fun w hw => ?_
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
          have := hidx_lt l (dedupClause_subset hl)
          rw [hagree _ (by omega)]
  · simp only [↓reduceIte]
    rw [hagree o (by omega), hagree (o + 1) (by omega)]

/-- Exact classical action of `clauseToggle` on EVERY basis state `X : Fin W → Bool`. -/
theorem readBit_classicalRun_clauseToggle_all {W o t : ℕ} {φ : CNF ℕ} {mcxAnc : List ℕ}
    {c : Clause ℕ} (hc : c ∈ φ) (ht_ge : o + 6 + φ.vars.length ≤ t) (ht_lt : t < W)
    (hanc_len : φ.vars.length ≤ mcxAnc.length) (hanc_nd : mcxAnc.Nodup)
    (hanc_range : ∀ a ∈ mcxAnc, o + 6 + φ.vars.length ≤ a ∧ a ≠ t ∧ a < W)
    (X : Fin W → Bool) (q : ℕ) :
    readBit (GateCode.classicalRun ((clauseToggle φ o mcxAnc c t).map HTOFGate.toGateCode) X) q =
      if q = t then readBit X t ^^ clauseToggleVal φ o c X else readBit X q := by
  by_cases htop : readBit X o = true ∧ readBit X (o + 1) = true
  · rw [clauseToggleVal_of_top htop.1 htop.2]
    exact readBit_classicalRun_clauseToggle hc ht_ge ht_lt hanc_len hanc_nd hanc_range
      X htop.1 htop.2 q
  have htop_false : (readBit X o && readBit X (o + 1)) = false := by
    cases h0 : readBit X o <;> cases h1 : readBit X (o + 1) <;> simp_all
  have hidx_lt : ∀ l ∈ dedupClause c, φ.vars.idxOf l.1 < φ.vars.length := fun l hl =>
    List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, dedupClause_subset hl⟩)
  unfold clauseToggle clauseToggleVal
  by_cases htaut : isTautClause c = true
  · simp only [htaut, ↓reduceIte]
    rw [List.map_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
      GateCode.readBit_classicalStep]
    simp only [HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
      List.all_nil, Bool.and_true, ht_lt, and_true]
    by_cases hqt : q = t <;> simp [hqt]
  have hnt : isTautClause c = false := Bool.eq_false_iff.mpr htaut
  simp only [hnt, Bool.false_eq_true, ↓reduceIte]
  set dc := dedupClause c
  by_cases hlen0 : dc.length = 0
  · simp only [hlen0, ↓reduceIte]; by_cases hqt : q = t <;> simp [hqt]
  simp only [hlen0, ↓reduceIte]
  by_cases hlen1 : dc.length = 1
  · simp only [hlen1, ↓reduceIte]
    set l := dc.getD 0 (0, false)
    cases hl2 : l.2
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.readBit_classicalStep,
        HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
        List.all_nil, Bool.and_true, ht_lt, and_true]
      have ho_ne : o ≠ t := by omega
      have ho1_ne : o + 1 ≠ t := by omega
      by_cases hqt : q = t
      · subst hqt
        simp [ho_ne, ho1_ne]
      · simp [hqt]
    · simp only [↓reduceIte, List.map_singleton, GateCode.classicalRun_cons,
        GateCode.classicalRun_nil, GateCode.readBit_classicalStep, HTOFGate.toGateCode_tof,
        GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true,
        ht_lt, and_true]
      by_cases hqt : q = t <;> simp [hqt]
  simp only [hlen1, ↓reduceIte, htop_false, Bool.false_eq_true]
  set ws := dc.map fun l => o + 6 + φ.vars.idxOf l.1
  set flips := (dc.filter (·.2)).map fun l => HTOFGate.tof o (o + 1) (o + 6 + φ.vars.idxOf l.1)
  have hws_len : 2 ≤ ws.length := by simp [ws]; omega
  obtain ⟨hws_nd, hws_lt, (hws_le_n : ws.length ≤ φ.vars.length), hnd_all⟩ :=
    dedupClause_ws_props hc ht_ge hanc_nd hanc_range
  have hflips_id : ∀ (ls : List (Literal ℕ)) (Z : Fin W → Bool),
      (readBit Z o && readBit Z (o + 1)) = false →
      GateCode.classicalRun
        ((ls.map fun l => HTOFGate.tof o (o + 1) (o + 6 + φ.vars.idxOf l.1)).map
          HTOFGate.toGateCode) Z = Z := by
    intro ls
    induction ls with
    | nil => intro Z _; rfl
    | cons l ls ih =>
      intro Z hZ
      rw [List.map_cons, List.map_cons, GateCode.classicalRun_cons]
      have hstep : GateCode.classicalStep
          (HTOFGate.tof o (o + 1) (o + 6 + φ.vars.idxOf l.1)).toGateCode Z = Z := by
        refine funext_readBit fun r => ?_
        rw [GateCode.readBit_classicalStep]
        simp [HTOFGate.toGateCode_tof, hZ]
      rw [hstep]
      exact ih Z hZ
  rw [List.map_append, List.map_append, List.map_append, List.map_singleton,
    GateCode.classicalRun_append, GateCode.classicalRun_append, GateCode.classicalRun_append,
    hflips_id _ X htop_false]
  set X2 := GateCode.classicalRun ((mcxDirty ws t mcxAnc).map HTOFGate.toGateCode) X
  have hX2 (r : ℕ) : readBit X2 r =
      if r = t then readBit X t ^^ ws.all (readBit X) else readBit X r :=
    readBit_classicalRun_mcxDirty hws_len (by omega) hnd_all
      (fun w hw => by have := hws_lt w hw; omega) ht_lt
      (fun a ha => (hanc_range a (List.mem_of_mem_take ha)).2.2) X r
  have hX2_top : (readBit X2 o && readBit X2 (o + 1)) = false := by
    rw [hX2, hX2]; simp [show o ≠ t by omega, show o + 1 ≠ t by omega, htop_false]
  rw [hflips_id _ X2 hX2_top, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep]
  simp only [HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk, List.all_cons,
    List.all_nil, Bool.and_true]
  rw [hX2_top]
  simp [hX2]

/-! ### Flat balanced-binary-tree dirty-ancilla AND combinator -/

/-- Ceiling binary logarithm `⌈log₂ m⌉`, computable in unary in polynomial time. -/
@[expose] def ceilLog2 (m : ℕ) : ℕ :=
  (List.range (m + 1)).countP fun k => decide (2 ^ k < m)

/-- `2 ^ ceilLog2 m` computed directly in unary via `countP`. -/
@[expose] def pow2Unary (m : ℕ) : ℕ :=
  (List.range (2 * m + 2)).countP fun j => decide (j < 2 ^ ceilLog2 m)

private theorem countP_range_mono {P : ℕ → Bool}
    (hmono : ∀ i j, i ≤ j → P j = true → P i = true) (N : ℕ) :
    (∀ k < (List.range N).countP P, P k = true) ∧
      ∀ k, (List.range N).countP P ≤ k → k < N → P k = false := by
  induction N with
  | zero => exact ⟨fun k hk => by simp at hk, fun k _ hk => by omega⟩
  | succ N ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    cases hPN : P N with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      refine ⟨ih.1, fun k hk1 hk2 => ?_⟩
      by_cases hN : k = N
      · exact hN ▸ hPN
      · exact ih.2 k hk1 (by omega)
    | true =>
      have hall : (List.range N).countP P = N := by
        rw [List.countP_eq_length.mpr (fun j hj => hmono j N (by rw [List.mem_range] at hj; omega)
          hPN), List.length_range]
      simp only [↓reduceIte, hall]
      refine ⟨fun k hk => hmono k N (by omega) hPN, fun k hk1 hk2 => by omega⟩

private theorem ceilLog2_spec (m : ℕ) :
    (∀ k < ceilLog2 m, 2 ^ k < m) ∧ m ≤ 2 ^ ceilLog2 m := by
  have hmono : ∀ i j, i ≤ j → decide (2 ^ j < m) = true → decide (2 ^ i < m) = true := by
    intro i j hij hj
    rw [decide_eq_true_iff] at hj ⊢
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hij) hj
  have h := countP_range_mono hmono (m + 1)
  have hlt_le : ceilLog2 m ≤ m := by
    by_contra hgt
    have hlt : m < ceilLog2 m := by omega
    have hm := of_decide_eq_true (h.1 m hlt)
    have hpow : m < 2 ^ m := Nat.lt_two_pow_self
    omega
  refine ⟨fun k hk => of_decide_eq_true (h.1 k hk), ?_⟩
  have hf := h.2 (ceilLog2 m) le_rfl (by omega)
  rw [decide_eq_false_iff_not] at hf
  omega

theorem le_two_pow_ceilLog2 (m : ℕ) : m ≤ 2 ^ ceilLog2 m :=
  (ceilLog2_spec m).2

theorem two_pow_ceilLog2_le (m : ℕ) : 2 ^ ceilLog2 m ≤ 2 * m + 1 := by
  cases hc : ceilLog2 m with
  | zero => simp
  | succ k =>
    have hlt : 2 ^ k < m := (ceilLog2_spec m).1 k (by omega)
    rw [pow_succ]; omega

private theorem countP_range_lt {B x : ℕ} (h : x ≤ B) :
    (List.range B).countP (fun j => decide (j < x)) = x := by
  induction B with
  | zero => simp; omega
  | succ B ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hBx : B < x
    · have hEq : x = B + 1 := by omega
      subst hEq
      simp only [Nat.lt_succ_self, decide_true, ↓reduceIte]
      have hfull : (List.range B).countP (fun j => decide (j < B + 1)) = B := by
        rw [List.countP_eq_length.mpr (fun j hj => by rw [List.mem_range] at hj; simp; omega),
          List.length_range]
      rw [hfull]
    · simp only [hBx, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih (by omega)

theorem pow2Unary_eq (m : ℕ) : pow2Unary m = 2 ^ ceilLog2 m :=
  countP_range_lt (by have := two_pow_ceilLog2_le m; omega)

/-- `4 ^ r` computed in unary (bounded by `p2 * p2`). -/
@[expose] def pow4Unary (p2 r : ℕ) : ℕ :=
  (List.range (p2 * p2 + 1)).countP fun j => decide (j < 2 ^ (2 * r))

/-- `2 ^ k` computed in unary (bounded by `2 * p2`). -/
@[expose] def pow2OfKUnary (p2 k : ℕ) : ℕ :=
  (List.range (2 * p2 + 1)).countP fun j => decide (j < 2 ^ k)

/-- Binary leaf index at depth `k` along base-4 traversal step `s`. -/
@[expose] def leafAtBin (s p2 d k : ℕ) : ℕ :=
  ((List.range k).map fun j => ((s / pow4Unary p2 (d - 1 - j)) % 2) * 2 ^ (k - 1 - j)).sum

/-- Unary leaf index at depth `k` along base-4 traversal step `s`. -/
@[expose] def leafAtUnary (s p2 d k : ℕ) : ℕ :=
  (List.range (2 * p2 + 1)).countP fun j => decide (j < leafAtBin s p2 d k)

/-- Heap node index `2^k + leaf` at depth `k` along base-4 traversal step `s`. -/
@[expose] def nodeAtUnary (s p2 d k : ℕ) : ℕ :=
  pow2OfKUnary p2 k + leafAtUnary s p2 d k

/-- Recursive balanced binary tree dirty-ancilla AND combinator. -/
@[expose] def treeRec (leafFn : ℕ → ℕ → List HTOFGate) (ancBase : ℕ) :
    ℕ → ℕ → ℕ → List HTOFGate
  | 0, node, leafIdx => leafFn leafIdx (ancBase + node)
  | d + 1, node, leafIdx =>
    let g := HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1) (ancBase + node)
    let left := treeRec leafFn ancBase d (2 * node) (2 * leafIdx)
    let right := treeRec leafFn ancBase d (2 * node + 1) (2 * leafIdx + 1)
    [g] ++ left ++ [g] ++ right ++ [g] ++ left ++ [g] ++ right

/-- Flat `List.flatMap` equivalent of `treeRec`, directly `ComputableInPolyTime`. -/
@[expose] def treeFlat (leafFn : ℕ → ℕ → List HTOFGate) (ancBase d p2 : ℕ) : List HTOFGate :=
  (List.range (p2 * p2)).flatMap fun s =>
    ((List.range d).flatMap fun k =>
      let r := d - 1 - k
      let node := nodeAtUnary s p2 d k
      if s % pow4Unary p2 r = 0 then
        [HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1) (ancBase + node)]
      else []) ++
    leafFn (leafAtUnary s p2 d d) (ancBase + nodeAtUnary s p2 d d)

private theorem pow4Unary_eq {d r : ℕ} (hr : r ≤ d) :
    pow4Unary (2 ^ d) r = 4 ^ r := by
  have hle : 2 ^ (2 * r) ≤ 2 ^ d * 2 ^ d := by
    rw [← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow4Unary, countP_range_lt (by omega), pow_mul]; norm_num

private theorem pow2OfKUnary_eq {d k : ℕ} (hk : k ≤ d) :
    pow2OfKUnary (2 ^ d) k = 2 ^ k := by
  have hle : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk
  rw [pow2OfKUnary, countP_range_lt (by omega)]

private theorem leafAtBin_lt {s d k : ℕ} (hk : k ≤ d) :
    leafAtBin s (2 ^ d) d k < 2 ^ k := by
  induction k with
  | zero => simp [leafAtBin]
  | succ k ih =>
    have hsplit : leafAtBin s (2 ^ d) d (k + 1) =
        2 * leafAtBin s (2 ^ d) d k + (s / 4 ^ (d - 1 - k)) % 2 := by
      unfold leafAtBin
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, pow4Unary_eq (by omega)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      have hmul : ∀ l : List ℕ, (l.map (2 * ·)).sum = 2 * l.sum := by
        intro l; induction l with | nil => simp | cons a l ih' => simp [ih', Nat.mul_add]
      rw [← hmul, List.map_map]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      rw [List.mem_range] at hj
      simp only [Function.comp_apply]
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ]
      ring
    rw [hsplit, pow_succ]
    have hlt := ih (by omega)
    have hmod : (s / 4 ^ (d - 1 - k)) % 2 < 2 := Nat.mod_lt _ (by omega)
    omega

private theorem leafAtUnary_eq {s d k : ℕ} (hk : k ≤ d) :
    leafAtUnary s (2 ^ d) d k = leafAtBin s (2 ^ d) d k := by
  have hlt := leafAtBin_lt (s := s) hk
  have hle : 2 ^ k ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk
  exact countP_range_lt (by omega)

/-- Exact identity `treeFlat = treeRec` when `p2 = 2 ^ d`. -/
theorem treeFlat_eq_treeRec (leafFn : ℕ → ℕ → List HTOFGate) (ancBase d : ℕ) :
    treeFlat leafFn ancBase d (2 ^ d) = treeRec leafFn ancBase d 1 0 := by
  have hgen : ∀ (d : ℕ) (node leafIdx : ℕ) (leafFn : ℕ → ℕ → List HTOFGate),
      (List.range (4 ^ d)).flatMap (fun s =>
        ((List.range d).flatMap fun k =>
          let r := d - 1 - k
          let l := leafAtBin s (2 ^ d) d k
          let nd := 2 ^ k * node + l
          if s % 4 ^ r = 0 then
            [HTOFGate.tof (ancBase + 2 * nd) (ancBase + 2 * nd + 1) (ancBase + nd)]
          else []) ++
        leafFn (2 ^ d * leafIdx + leafAtBin s (2 ^ d) d d)
          (ancBase + (2 ^ d * node + leafAtBin s (2 ^ d) d d))) =
      treeRec leafFn ancBase d node leafIdx := by
    intro d
    induction d with
    | zero =>
      intro node leafIdx leafFn
      simp [treeRec, leafAtBin]
    | succ d ih =>
      intro node leafIdx leafFn
      have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ, mul_comm]
      have hsplit_range : List.range (4 ^ (d + 1)) =
          ([0, 1, 2, 3] : List ℕ).flatMap fun q =>
            (List.range (4 ^ d)).map fun s' => q * 4 ^ d + s' := by
        rw [h4]
        refine List.ext_getElem (by simp; ring) fun i hi1 hi2 => ?_
        rw [List.getElem_range]
        -- Direct decomposition of 4 blocks of length `4 ^ d`
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hi2 ⊢
        by_cases h0 : i < 4 ^ d
        · rw [List.getElem_append_left (by simp [h0]), List.getElem_map, List.getElem_range]; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          by_cases h1 : i - 4 ^ d < 4 ^ d
          · rw [List.getElem_append_left (by simp [h1]), List.getElem_map,
            List.getElem_range]; omega
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_range]
            by_cases h2 : i - 4 ^ d - 4 ^ d < 4 ^ d
            · rw [List.getElem_append_left (by simp [h2]), List.getElem_map,
              List.getElem_range]; omega
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_map, List.length_range]
              rw [List.getElem_map, List.getElem_range]; omega
      rw [hsplit_range]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append]
      have hblock (q : ℕ) :
          ((List.range (4 ^ d)).map fun s' => q * 4 ^ d + s').flatMap (fun s =>
            ((List.range (d + 1)).flatMap fun k =>
              let r := (d + 1) - 1 - k
              let l := leafAtBin s (2 ^ (d + 1)) (d + 1) k
              let nd := 2 ^ k * node + l
              if s % 4 ^ r = 0 then
                [HTOFGate.tof (ancBase + 2 * nd) (ancBase + 2 * nd + 1) (ancBase + nd)]
              else []) ++
            leafFn (2 ^ (d + 1) * leafIdx + leafAtBin s (2 ^ (d + 1)) (d + 1) (d + 1))
              (ancBase + (2 ^ (d + 1) * node + leafAtBin s (2 ^ (d + 1)) (d + 1) (d + 1)))) =
          [HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1) (ancBase + node)] ++
            treeRec leafFn ancBase d (2 * node + q % 2) (2 * leafIdx + q % 2) := by
        rw [List.flatMap_map]
        have hleaf_shift (s' : ℕ) (hs' : s' < 4 ^ d) (k : ℕ) (hk : k ≤ d) :
            leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) (k + 1) =
              (q % 2) * 2 ^ k + leafAtBin s' (2 ^ d) d k := by
          unfold leafAtBin
          rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          congr 1
          · rw [pow4Unary_eq (by omega)]
            simp only [Nat.sub_zero, Nat.add_sub_cancel]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt hs', Nat.zero_add]
          · congr 1
            refine List.map_congr_left fun j hj => ?_
            rw [List.mem_range] at hj
            simp only [Function.comp_apply]
            have h1 : d + 1 - 1 - (j + 1) = d - 1 - j := by omega
            have h2 : k + 1 - 1 - (j + 1) = k - 1 - j := by omega
            rw [h1, h2, pow4Unary_eq (by omega), pow4Unary_eq (by omega)]
            have hdvd : 4 ^ (d - 1 - j) ∣ 4 ^ d := Nat.pow_dvd_pow 4 (by omega)
            obtain ⟨c, hc⟩ := hdvd
            have hdiv : (q * 4 ^ d + s') / 4 ^ (d - 1 - j) =
                q * c + s' / 4 ^ (d - 1 - j) := by
              rw [show q * 4 ^ d + s' = s' + (q * c) * 4 ^ (d - 1 - j) by rw [hc]; ring,
                Nat.add_mul_div_right _ _ (by positivity), Nat.add_comm]
            have hceven : c % 2 = 0 := by
              have h4dvd : 4 ∣ c := by
                have hlt_exp : d - 1 - j + 1 ≤ d := by omega
                have hpow : 4 ^ (d - 1 - j) * 4 ∣ 4 ^ d := by
                  rw [← pow_succ]; exact Nat.pow_dvd_pow 4 hlt_exp
                rw [hc] at hpow
                exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp hpow
              omega
            rw [hdiv, Nat.add_mod, Nat.mul_mod, hceven, mul_zero, Nat.zero_mod, zero_add,
              Nat.mod_mod]
        have hrange_pos : 0 < 4 ^ d := by positivity
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : 4 ^ d ≠ 0)
        -- Factor out the single root gate emitted only at `s' = 0`
        have hstep_eq (s' : ℕ) (hs' : s' < 4 ^ d) :
            ((List.range (d + 1)).flatMap fun k =>
              let r := (d + 1) - 1 - k
              let l := leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) k
              let nd := 2 ^ k * node + l
              if (q * 4 ^ d + s') % 4 ^ r = 0 then
                [HTOFGate.tof (ancBase + 2 * nd) (ancBase + 2 * nd + 1) (ancBase + nd)]
              else []) ++
            leafFn (2 ^ (d + 1) * leafIdx + leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) (d +
              1))
              (ancBase + (2 ^ (d + 1) * node +
                leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) (d + 1))) =
            (if s' = 0 then
              [HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1) (ancBase + node)]
             else []) ++
            (((List.range d).flatMap fun k =>
              let r := d - 1 - k
              let l := leafAtBin s' (2 ^ d) d k
              let nd := 2 ^ k * (2 * node + q % 2) + l
              if s' % 4 ^ r = 0 then
                [HTOFGate.tof (ancBase + 2 * nd) (ancBase + 2 * nd + 1) (ancBase + nd)]
              else []) ++
            leafFn (2 ^ d * (2 * leafIdx + q % 2) + leafAtBin s' (2 ^ d) d d)
              (ancBase + (2 ^ d * (2 * node + q % 2) + leafAtBin s' (2 ^ d) d d))) := by
          rw [List.range_succ_eq_map, List.flatMap_cons, List.append_assoc]
          congr 1
          · simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul, leafAtBin,
              List.range_zero, List.map_nil, List.sum_nil, add_zero]
            have hmod0 : (q * 4 ^ d + s') % 4 ^ d = s' := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs']
            rw [hmod0]
          · congr 1
            · rw [List.flatMap_map]
              refine List.flatMap_congr fun k hk => ?_
              rw [List.mem_range] at hk
              have hnd : 2 ^ (k + 1) * node +
                  leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) (k + 1) =
                  2 ^ k * (2 * node + q % 2) + leafAtBin s' (2 ^ d) d k := by
                rw [hleaf_shift s' hs' k (by omega), pow_succ]; ring
              have hr_eq : d + 1 - 1 - (k + 1) = d - 1 - k := by omega
              have hmod_eq : (q * 4 ^ d + s') % 4 ^ (d - 1 - k) = s' % 4 ^ (d - 1 - k) := by
                obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 4 (show d - 1 - k ≤ d by omega)
                rw [show q * 4 ^ d + s' = s' + (q * c) * 4 ^ (d - 1 - k) by rw [hc]; ring,
                  Nat.add_mul_mod_self_right]
              simp only [hr_eq, hnd, hmod_eq]
            · rw [hleaf_shift s' hs' d le_rfl]
              congr 1
              · rw [pow_succ]; ring
              · rw [pow_succ]; ring
        have hrange_eq : List.range (4 ^ d) = 0 :: (List.range m).map (· + 1) := by
          rw [hm, List.range_succ_eq_map]
        rw [hrange_eq, List.flatMap_cons, hstep_eq 0 hrange_pos, List.append_assoc]
        simp only [↓reduceIte]
        congr 1
        set fChild : ℕ → List HTOFGate := fun s' =>
          ((List.range d).flatMap fun k =>
            let r := d - 1 - k
            let l := leafAtBin s' (2 ^ d) d k
            let nd := 2 ^ k * (2 * node + q % 2) + l
            if s' % 4 ^ r = 0 then
              [HTOFGate.tof (ancBase + 2 * nd) (ancBase + 2 * nd + 1) (ancBase + nd)]
            else []) ++
          leafFn (2 ^ d * (2 * leafIdx + q % 2) + leafAtBin s' (2 ^ d) d d)
            (ancBase + (2 ^ d * (2 * node + q % 2) + leafAtBin s' (2 ^ d) d d))
        have htail_eq :
            (((List.range m).map (· + 1)).flatMap fun s' =>
              ((List.range (d + 1)).flatMap fun k =>
                let r := (d + 1) - 1 - k
                let l := leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) k
                let nd := 2 ^ k * node + l
                if (q * 4 ^ d + s') % 4 ^ r = 0 then
                  [HTOFGate.tof (ancBase + 2 * nd) (ancBase + 2 * nd + 1) (ancBase + nd)]
                else []) ++
              leafFn (2 ^ (d + 1) * leafIdx + leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) (d +
                1))
                (ancBase + (2 ^ (d + 1) * node +
                  leafAtBin (q * 4 ^ d + s') (2 ^ (d + 1)) (d + 1) (d + 1)))) =
            ((List.range m).map (· + 1)).flatMap fChild := by
          refine List.flatMap_congr fun s' hs' => ?_
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs'
          rw [List.mem_range] at hj
          rw [hstep_eq (j + 1) (by omega)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, List.nil_append, fChild]
        rw [htail_eq]
        change fChild 0 ++ ((List.range m).map (· + 1)).flatMap fChild = _
        rw [← List.flatMap_cons, ← hrange_eq]
        exact ih (2 * node + q % 2) (2 * leafIdx + q % 2) leafFn
      simp only [hblock]
      simp [treeRec, List.append_assoc]
  have h0 := hgen d 1 0 leafFn
  have h4eq : 2 ^ d * 2 ^ d = 4 ^ d := by rw [← mul_pow]; norm_num
  rw [treeFlat, h4eq, ← h0]
  refine List.flatMap_congr fun s _ => ?_
  congr 1
  · refine List.flatMap_congr fun k hk => ?_
    rw [List.mem_range] at hk
    simp only [nodeAtUnary, pow2OfKUnary_eq (show k ≤ d by omega),
      leafAtUnary_eq (show k ≤ d by omega), pow4Unary_eq (show d - 1 - k ≤ d by omega), mul_one]
  · simp only [nodeAtUnary, pow2OfKUnary_eq le_rfl, leafAtUnary_eq le_rfl, mul_zero, zero_add,
      mul_one]

/-- Every gate in `treeRec` is a well-formed `TOF` gate whenever all leaves are well-formed
`TOF`. -/
theorem treeRec_wf {W ancBase : ℕ} (leafFn : ℕ → ℕ → List HTOFGate) (d : ℕ) :
    ∀ (node leafIdx : ℕ), 1 ≤ node → ancBase + 2 ^ d * (node + 1) ≤ W →
      (∀ i < 2 ^ d, ∀ g ∈ leafFn (2 ^ d * leafIdx + i) (ancBase + 2 ^ d * node + i),
        g.WellFormed W ∧ ∃ c₁ c₂ tgt, g = HTOFGate.tof c₁ c₂ tgt) →
      ∀ g ∈ treeRec leafFn ancBase d node leafIdx,
        g.WellFormed W ∧ ∃ c₁ c₂ tgt, g = HTOFGate.tof c₁ c₂ tgt := by
  induction d with
  | zero =>
    intro node leafIdx _ _ hleaf g hg
    exact hleaf 0 (by norm_num) g (by simpa [treeRec] using hg)
  | succ d ih =>
    intro node leafIdx hnode hW hleaf g hg
    have hpow_ge : 2 ≤ 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      rw [pow_succ]; omega
    have h2n_lt : ancBase + 2 * node + 1 < W := by
      have : 2 * (node + 1) ≤ 2 ^ (d + 1) * (node + 1) := Nat.mul_le_mul_right _ hpow_ge
      omega
    have hg0_wf : (HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1)
        (ancBase + node)).WellFormed W :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    have hW_L : ancBase + 2 ^ d * (2 * node + 1) ≤ W := by
      have : 2 ^ d * (2 * node + 1) ≤ 2 ^ (d + 1) * (node + 1) := by
        rw [pow_succ]; nlinarith [Nat.one_le_pow d 2 (by norm_num)]
      omega
    have hW_R : ancBase + 2 ^ d * (2 * node + 1 + 1) ≤ W := by
      have : 2 ^ d * (2 * node + 1 + 1) = 2 ^ (d + 1) * (node + 1) := by rw [pow_succ]; ring
      omega
    have hL : ∀ i < 2 ^ d, ∀ g' ∈ leafFn (2 ^ d * (2 * leafIdx) + i)
        (ancBase + 2 ^ d * (2 * node) + i),
        g'.WellFormed W ∧ ∃ c₁ c₂ tgt, g' = HTOFGate.tof c₁ c₂ tgt := fun i hi => by
      have h1 : 2 ^ d * (2 * leafIdx) + i = 2 ^ (d + 1) * leafIdx + i := by rw [pow_succ]; ring
      have h2 : ancBase + 2 ^ d * (2 * node) + i = ancBase + 2 ^ (d + 1) * node + i := by
        rw [pow_succ]; ring
      rw [h1, h2]; exact hleaf i (by rw [pow_succ]; omega)
    have hR : ∀ i < 2 ^ d, ∀ g' ∈ leafFn (2 ^ d * (2 * leafIdx + 1) + i)
        (ancBase + 2 ^ d * (2 * node + 1) + i),
        g'.WellFormed W ∧ ∃ c₁ c₂ tgt, g' = HTOFGate.tof c₁ c₂ tgt := fun i hi => by
      have h1 : 2 ^ d * (2 * leafIdx + 1) + i = 2 ^ (d + 1) * leafIdx + (2 ^ d + i) := by
        rw [pow_succ]; ring
      have h2 : ancBase + 2 ^ d * (2 * node + 1) + i =
          ancBase + 2 ^ (d + 1) * node + (2 ^ d + i) := by rw [pow_succ]; ring
      rw [h1, h2]; exact hleaf (2 ^ d + i) (by rw [pow_succ]; omega)
    simp only [treeRec, List.mem_append, List.mem_singleton] at hg
    rcases hg with ((((((rfl | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact ⟨hg0_wf, _, _, _, rfl⟩
    · exact ih (2 * node) (2 * leafIdx) (by omega) hW_L hL g h
    · exact ⟨hg0_wf, _, _, _, rfl⟩
    · exact ih (2 * node + 1) (2 * leafIdx + 1) (by omega) hW_R hR g h
    · exact ⟨hg0_wf, _, _, _, rfl⟩
    · exact ih (2 * node) (2 * leafIdx) (by omega) hW_L hL g h
    · exact ⟨hg0_wf, _, _, _, rfl⟩
    · exact ih (2 * node + 1) (2 * leafIdx + 1) (by omega) hW_R hR g h

/-- Semantics of `treeRec`: toggles wire `ancBase + node` by the conjunction of all `2^d` leaf
predicates and restores EVERY other qubit on EVERY basis state `Y` agreeing with `X` below
`ancBase`. -/
theorem readBit_classicalRun_treeRec {W ancBase : ℕ} (leafFn : ℕ → ℕ → List HTOFGate)
    (P : ℕ → (Fin W → Bool) → Bool) (d : ℕ) (X : Fin W → Bool) :
    ∀ (node leafIdx : ℕ), 1 ≤ node → ancBase + 2 ^ d * (node + 1) ≤ W →
      (∀ i < 2 ^ d, ∀ (Y : Fin W → Bool),
        (∀ q < ancBase, readBit Y q = readBit X q) →
        ∀ r, readBit (GateCode.classicalRun
          ((leafFn (2 ^ d * leafIdx + i) (ancBase + 2 ^ d * node +
            i)).map HTOFGate.toGateCode) Y) r =
          if r = ancBase + 2 ^ d * node + i then
            readBit Y (ancBase + 2 ^ d * node + i) ^^ P (2 ^ d * leafIdx + i) X
          else readBit Y r) →
      ∀ (Y : Fin W → Bool), (∀ q < ancBase, readBit Y q = readBit X q) →
        ∀ r, readBit (GateCode.classicalRun
          ((treeRec leafFn ancBase d node leafIdx).map HTOFGate.toGateCode) Y) r =
          if r = ancBase + node then
            readBit Y (ancBase + node) ^^
              (List.range (2 ^ d)).all (fun i => P (2 ^ d * leafIdx + i) X)
          else readBit Y r := by
  induction d with
  | zero =>
    intro node leafIdx _ _ hleaf Y hY r
    have h0 := hleaf 0 (by norm_num) Y hY r
    simpa [treeRec, pow_zero, one_mul, add_zero, List.range_one] using h0
  | succ d ih =>
    intro node leafIdx hnode hW hleaf Y hY r
    set g := HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1) (ancBase + node)
    set left := treeRec leafFn ancBase d (2 * node) (2 * leafIdx)
    set right := treeRec leafFn ancBase d (2 * node + 1) (2 * leafIdx + 1)
    have hpow_ge : 2 ≤ 2 ^ (d + 1) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      rw [pow_succ]; omega
    have ht_lt : ancBase + node < W := by
      have : 2 * (node + 1) ≤ 2 ^ (d + 1) * (node + 1) := Nat.mul_le_mul_right _ hpow_ge
      omega
    have hW_L : ancBase + 2 ^ d * (2 * node + 1) ≤ W := by
      have : 2 ^ d * (2 * node + 1) ≤ 2 ^ (d + 1) * (node + 1) := by
        rw [pow_succ]; nlinarith [Nat.one_le_pow d 2 (by norm_num)]
      omega
    have hW_R : ancBase + 2 ^ d * (2 * node + 1 + 1) ≤ W := by
      have : 2 ^ d * (2 * node + 1 + 1) = 2 ^ (d + 1) * (node + 1) := by rw [pow_succ]; ring
      omega
    have hL_leaf : ∀ i < 2 ^ d, ∀ (Z : Fin W → Bool),
        (∀ q < ancBase, readBit Z q = readBit X q) →
        ∀ q, readBit (GateCode.classicalRun
          ((leafFn (2 ^ d * (2 * leafIdx) + i) (ancBase + 2 ^ d * (2 * node) + i)).map
            HTOFGate.toGateCode) Z) q =
          if q = ancBase + 2 ^ d * (2 * node) + i then
            readBit Z (ancBase + 2 ^ d * (2 * node) + i) ^^ P (2 ^ d * (2 * leafIdx) + i) X
          else readBit Z q := fun i hi Z hZ q => by
      have h1 : 2 ^ d * (2 * leafIdx) + i = 2 ^ (d + 1) * leafIdx + i := by rw [pow_succ]; ring
      have h2 : ancBase + 2 ^ d * (2 * node) + i = ancBase + 2 ^ (d + 1) * node + i := by
        rw [pow_succ]; ring
      rw [h1, h2]; exact hleaf i (by rw [pow_succ]; omega) Z hZ q
    have hR_leaf : ∀ i < 2 ^ d, ∀ (Z : Fin W → Bool),
        (∀ q < ancBase, readBit Z q = readBit X q) →
        ∀ q, readBit (GateCode.classicalRun
          ((leafFn (2 ^ d * (2 * leafIdx + 1) + i) (ancBase + 2 ^ d * (2 * node + 1) + i)).map
            HTOFGate.toGateCode) Z) q =
          if q = ancBase + 2 ^ d * (2 * node + 1) + i then
            readBit Z (ancBase + 2 ^ d * (2 * node + 1) + i) ^^ P (2 ^ d * (2 * leafIdx + 1) + i) X
          else readBit Z q := fun i hi Z hZ q => by
      have h1 : 2 ^ d * (2 * leafIdx + 1) + i = 2 ^ (d + 1) * leafIdx + (2 ^ d + i) := by
        rw [pow_succ]; ring
      have h2 : ancBase + 2 ^ d * (2 * node + 1) + i =
          ancBase + 2 ^ (d + 1) * node + (2 ^ d + i) := by rw [pow_succ]; ring
      rw [h1, h2]; exact hleaf (2 ^ d + i) (by rw [pow_succ]; omega) Z hZ q
    set pL := (List.range (2 ^ d)).all (fun i => P (2 ^ d * (2 * leafIdx) + i) X)
    set pR := (List.range (2 ^ d)).all (fun i => P (2 ^ d * (2 * leafIdx + 1) + i) X)
    have hL : ∀ (Z : Fin W → Bool), (∀ q < ancBase, readBit Z q = readBit X q) →
        ∀ q, readBit (GateCode.classicalRun (left.map HTOFGate.toGateCode) Z) q =
          if q = ancBase + 2 * node then readBit Z (ancBase + 2 * node) ^^ pL
          else readBit Z q :=
      ih (2 * node) (2 * leafIdx) (by omega) hW_L hL_leaf
    have hR : ∀ (Z : Fin W → Bool), (∀ q < ancBase, readBit Z q = readBit X q) →
        ∀ q, readBit (GateCode.classicalRun (right.map HTOFGate.toGateCode) Z) q =
          if q = ancBase + 2 * node + 1 then readBit Z (ancBase + 2 * node + 1) ^^ pR
          else readBit Z q := by
      simpa only [Nat.add_assoc] using
        ih (2 * node + 1) (2 * leafIdx + 1) (by omega) hW_R hR_leaf
    have hg_step : ∀ (Z : Fin W → Bool) (q : ℕ),
        readBit (GateCode.classicalRun ([g].map HTOFGate.toGateCode) Z) q =
          if q = ancBase + node then
            readBit Z (ancBase + node) ^^
              (readBit Z (ancBase + 2 * node) && readBit Z (ancBase + 2 * node + 1))
          else readBit Z q := fun Z q => by
      rw [List.map_singleton, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
        GateCode.readBit_classicalStep]
      simp only [g, HTOFGate.toGateCode_tof, GateCode.target_mk, GateCode.controls_mk,
        List.all_cons, List.all_nil, Bool.and_true, ht_lt, and_true]
      by_cases hq : q = ancBase + node <;> simp [hq]
    -- Trace the 8 steps `Y → X1 → X2 → X3 → X4 → X5 → X6 → X7 → X8`.
    set X1 := GateCode.classicalRun ([g].map HTOFGate.toGateCode) Y
    set X2 := GateCode.classicalRun (left.map HTOFGate.toGateCode) X1
    set X3 := GateCode.classicalRun ([g].map HTOFGate.toGateCode) X2
    set X4 := GateCode.classicalRun (right.map HTOFGate.toGateCode) X3
    set X5 := GateCode.classicalRun ([g].map HTOFGate.toGateCode) X4
    set X6 := GateCode.classicalRun (left.map HTOFGate.toGateCode) X5
    set X7 := GateCode.classicalRun ([g].map HTOFGate.toGateCode) X6
    set X8 := GateCode.classicalRun (right.map HTOFGate.toGateCode) X7
    have hrun8 : GateCode.classicalRun
        ((treeRec leafFn ancBase (d + 1) node leafIdx).map HTOFGate.toGateCode) Y = X8 := by
      simp only [treeRec, List.map_append, GateCode.classicalRun_append, g, left, right,
        X1, X2, X3, X4, X5, X6, X7, X8]
    have hX1 : ∀ q, readBit X1 q = if q = ancBase + node then
        readBit Y (ancBase + node) ^^
          (readBit Y (ancBase + 2 * node) && readBit Y (ancBase + 2 * node + 1))
        else readBit Y q := hg_step Y
    have hX1_pre : ∀ q < ancBase, readBit X1 q = readBit X q := fun q hq => by
      simp only [hX1, show q ≠ ancBase + node by omega, ↓reduceIte, hY q hq]
    have hX2 : ∀ q, readBit X2 q = if q = ancBase + 2 * node then
        readBit X1 (ancBase + 2 * node) ^^ pL else readBit X1 q := hL X1 hX1_pre
    have hX2_pre : ∀ q < ancBase, readBit X2 q = readBit X q := fun q hq => by
      simp only [hX2, show q ≠ ancBase + 2 * node by omega, ↓reduceIte, hX1_pre q hq]
    have hX3 : ∀ q, readBit X3 q = if q = ancBase + node then
        readBit X2 (ancBase + node) ^^
          (readBit X2 (ancBase + 2 * node) && readBit X2 (ancBase + 2 * node + 1))
        else readBit X2 q := hg_step X2
    have hX3_pre : ∀ q < ancBase, readBit X3 q = readBit X q := fun q hq => by
      simp only [hX3, show q ≠ ancBase + node by omega, ↓reduceIte, hX2_pre q hq]
    have hX4 : ∀ q, readBit X4 q = if q = ancBase + 2 * node + 1 then
        readBit X3 (ancBase + 2 * node + 1) ^^ pR else readBit X3 q := hR X3 hX3_pre
    have hX4_pre : ∀ q < ancBase, readBit X4 q = readBit X q := fun q hq => by
      simp only [hX4, show q ≠ ancBase + 2 * node + 1 by omega, ↓reduceIte, hX3_pre q hq]
    have hX5 : ∀ q, readBit X5 q = if q = ancBase + node then
        readBit X4 (ancBase + node) ^^
          (readBit X4 (ancBase + 2 * node) && readBit X4 (ancBase + 2 * node + 1))
        else readBit X4 q := hg_step X4
    have hX5_pre : ∀ q < ancBase, readBit X5 q = readBit X q := fun q hq => by
      simp only [hX5, show q ≠ ancBase + node by omega, ↓reduceIte, hX4_pre q hq]
    have hX6 : ∀ q, readBit X6 q = if q = ancBase + 2 * node then
        readBit X5 (ancBase + 2 * node) ^^ pL else readBit X5 q := hL X5 hX5_pre
    have hX6_pre : ∀ q < ancBase, readBit X6 q = readBit X q := fun q hq => by
      simp only [hX6, show q ≠ ancBase + 2 * node by omega, ↓reduceIte, hX5_pre q hq]
    have hX7 : ∀ q, readBit X7 q = if q = ancBase + node then
        readBit X6 (ancBase + node) ^^
          (readBit X6 (ancBase + 2 * node) && readBit X6 (ancBase + 2 * node + 1))
        else readBit X6 q := hg_step X6
    have hX7_pre : ∀ q < ancBase, readBit X7 q = readBit X q := fun q hq => by
      simp only [hX7, show q ≠ ancBase + node by omega, ↓reduceIte, hX6_pre q hq]
    have hX8 : ∀ q, readBit X8 q = if q = ancBase + 2 * node + 1 then
        readBit X7 (ancBase + 2 * node + 1) ^^ pR else readBit X7 q := hR X7 hX7_pre
    have hne1 : ancBase + node ≠ ancBase + 2 * node := by omega
    have hne2 : ancBase + node ≠ ancBase + 2 * node + 1 := by omega
    have hne3 : ancBase + 2 * node ≠ ancBase + 2 * node + 1 := by omega
    -- Show `pL && pR` equals the range-`2^(d+1)` `all`.
    have hall_eq : (List.range (2 ^ (d + 1))).all (fun i => P (2 ^ (d + 1) * leafIdx + i) X) =
        (pL && pR) := by
      have hsplit : List.range (2 ^ (d + 1)) =
          List.range (2 ^ d) ++ (List.range (2 ^ d)).map (2 ^ d + ·) := by
        rw [pow_succ, mul_two, List.range_add]
      rw [hsplit, List.all_append, List.all_map]
      congr 1
      · congr 1; funext i; congr 1; rw [pow_succ]; ring
      · congr 1; funext i; simp only [Function.comp_apply]; congr 1; rw [pow_succ]; ring
    rw [hrun8, hall_eq]
    by_cases hr1 : r = ancBase + node
    · subst hr1
      simp only [hX8, hX7, hX6, hX5, hX4, hX3, hX2, hX1, hne1, hne2, hne3, hne1.symm, hne2.symm,
        hne3.symm, ↓reduceIte]
      cases readBit Y (ancBase + node) <;> cases readBit Y (ancBase + 2 * node) <;>
        cases readBit Y (ancBase + 2 * node + 1) <;> cases pL <;> cases pR <;> rfl
    · simp only [hr1, ↓reduceIte]
      by_cases hr2 : r = ancBase + 2 * node
      · subst hr2
        simp only [hX8, hX7, hX6, hX5, hX4, hX3, hX2, hX1, hne3, hne1.symm, ↓reduceIte]
        cases readBit Y (ancBase + 2 * node) <;> cases pL <;> rfl
      · by_cases hr3 : r = ancBase + 2 * node + 1
        · subst hr3
          simp only [hX8, hX7, hX6, hX5, hX4, hX3, hX2, hX1, hne2.symm, hne3.symm, ↓reduceIte]
          cases readBit Y (ancBase + 2 * node + 1) <;> cases pR <;> rfl
        · simp only [hX8, hX7, hX6, hX5, hX4, hX3, hX2, hX1, hr1, hr2, hr3, ↓reduceIte]

theorem isTautClause_def (c : Clause ℕ) :
    isTautClause c = c.any fun l => c.any fun l' => (l.1 == l'.1) && (l.2 != l'.2) :=
  rfl

theorem dedupClause_def (c : Clause ℕ) :
    dedupClause c =
      ((List.range c.length).filter fun i =>
        (c.map Prod.fst).idxOf (c.getD i (0, false)).1 == i).map fun i => c.getD i (0, false) :=
  rfl

theorem clauseToggle_def (φ : CNF ℕ) (o : ℕ) (mcxAnc : List ℕ) (c : Clause ℕ) (t : ℕ) :
    clauseToggle φ o mcxAnc c t =
      if isTautClause c then
        [HTOFGate.tof o (o + 1) t]
      else
        let dc := dedupClause c
        if dc.length = 0 then []
        else if dc.length = 1 then
          let l := dc.getD 0 (0, false)
          let w := o + 6 + φ.vars.idxOf l.1
          if l.2 then [HTOFGate.tof o w t] else [HTOFGate.tof o w t, HTOFGate.tof o (o + 1) t]
        else
          let flips := (dc.filter (·.2)).map fun l =>
            HTOFGate.tof o (o + 1) (o + 6 + φ.vars.idxOf l.1)
          let ws := dc.map fun l => o + 6 + φ.vars.idxOf l.1
          flips ++ mcxDirty ws t mcxAnc ++ flips ++ [HTOFGate.tof o (o + 1) t] :=
  rfl

theorem clauseToggleVal_def {W : ℕ} (φ : CNF ℕ) (o : ℕ) (c : Clause ℕ) (X : Fin W → Bool) :
    clauseToggleVal φ o c X =
      if isTautClause c then
        readBit X o && readBit X (o + 1)
      else
        let dc := dedupClause c
        if dc.length = 0 then false
        else if dc.length = 1 then
          let l := dc.getD 0 (0, false)
          let w := o + 6 + φ.vars.idxOf l.1
          if l.2 then readBit X o && readBit X w
          else (readBit X o && readBit X w) ^^ (readBit X o && readBit X (o + 1))
        else
          if readBit X o && readBit X (o + 1) then
            c.eval (fun v => readBit X (o + 6 + φ.vars.idxOf v))
          else
            (dc.map fun l => o + 6 + φ.vars.idxOf l.1).all (readBit X) :=
  rfl

theorem ceilLog2_def (m : ℕ) :
    ceilLog2 m = (List.range (m + 1)).countP fun k => decide (2 ^ k < m) :=
  rfl

theorem pow2Unary_def (m : ℕ) :
    pow2Unary m = (List.range (2 * m + 2)).countP fun j => decide (j < 2 ^ ceilLog2 m) :=
  rfl

theorem pow4Unary_def (p2 r : ℕ) :
    pow4Unary p2 r = (List.range (p2 * p2 + 1)).countP fun j => decide (j < 2 ^ (2 * r)) :=
  rfl

theorem pow2OfKUnary_def (p2 k : ℕ) :
    pow2OfKUnary p2 k = (List.range (2 * p2 + 1)).countP fun j => decide (j < 2 ^ k) :=
  rfl

theorem leafAtBin_def (s p2 d k : ℕ) :
    leafAtBin s p2 d k =
      ((List.range k).map fun j => ((s / pow4Unary p2 (d - 1 - j)) % 2) * 2 ^ (k - 1 - j)).sum :=
  rfl

theorem leafAtUnary_def (s p2 d k : ℕ) :
    leafAtUnary s p2 d k =
      (List.range (2 * p2 + 1)).countP fun j => decide (j < leafAtBin s p2 d k) :=
  rfl

theorem nodeAtUnary_def (s p2 d k : ℕ) :
    nodeAtUnary s p2 d k = pow2OfKUnary p2 k + leafAtUnary s p2 d k :=
  rfl

theorem treeFlat_def (leafFn : ℕ → ℕ → List HTOFGate) (ancBase d p2 : ℕ) :
    treeFlat leafFn ancBase d p2 =
      (List.range (p2 * p2)).flatMap fun s =>
        ((List.range d).flatMap fun k =>
          let r := d - 1 - k
          let node := nodeAtUnary s p2 d k
          if s % pow4Unary p2 r = 0 then
            [HTOFGate.tof (ancBase + 2 * node) (ancBase + 2 * node + 1) (ancBase + node)]
          else []) ++
        leafFn (leafAtUnary s p2 d d) (ancBase + nodeAtUnary s p2 d d) :=
  rfl

end Papers.arxiv_2510_16420
