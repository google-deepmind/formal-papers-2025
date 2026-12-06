module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.MarkovObstruction
public import Papers.arxiv_2510_17551.ProductGridDP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Lagrangian Label-Setting Dynamic Programming

Section 5 (Subsection 5.3, Theorem `thm:labels`) of Benjamin Marsh, *The Algorithmic Geometry of
Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `Label`, `LabelDominates`, `labelCriteria`, `labelDominates_iff_le`, `labelDominates_refl`,
  `isEfficient_label_of_nondom`: full-tissue `(cost, P)` dominance and Pareto efficiency bridge.
* `insertLabel`, `pruneLabels`, `pruneLabels_spec`, `pruneLabels_isEfficient`: Pareto-frontier
  pruning operator and correctness invariants.
* `MenuInstance.layerActions`, `MenuInstance.stepLabel`, `MenuInstance.evalLabelsFrom`,
  `MenuInstance.expandLayer`, `exactLayerLabels`, `prunedLayerLabels`, `evalLabelsFrom_zero_plan`,
  `label_dominance_suffix_sound`, `exactLayerLabels_iff_exists_plan`, `prunedLayerLabels_exact`,
  `labelSettingWork`, `labelSetting_work_bound`: exactness of dominance pruning and transition
  work bound `(∑ j, G_j * M_j) * L_max`.

## Source correspondence

* `main.tex`: Section 5.3 (`thm:labels`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Lagrangian Label Setting (`thm:labels`) -/

section LabelSetting

/-- Exact full-tissue dynamic programming label `(cost, P)`. -/
abbrev Label (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-- Componentwise dominance order on `(cost, P)` labels: `C₁ ≤ C₂ ∧ ∀ i, P₁ i ≤ P₂ i`. -/
@[expose] def LabelDominates {n : ℕ} (L₁ L₂ : Label n) : Prop :=
  L₁.1 ≤ L₂.1 ∧ ∀ i, L₁.2 i ≤ L₂.2 i

/-- Criterion vector `Fin.cons L.1 (fun i => L.2 i) : Fin (n + 1) → ℝ` of a label `L`. -/
@[expose] def labelCriteria {n : ℕ} (L : Label n) : Fin (n + 1) → ℝ :=
  Fin.cons L.1 fun i => L.2 i

/-- `LabelDominates L₁ L₂` coincides with `labelCriteria L₁ ≤ labelCriteria L₂` in `Pi.preorder`. -/
@[simp, grind =]
theorem labelDominates_iff_le {n : ℕ} {L₁ L₂ : Label n} :
    LabelDominates L₁ L₂ ↔ labelCriteria L₁ ≤ labelCriteria L₂ := by
  simp only [LabelDominates, labelCriteria, Pi.le_def, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]

/-- Reflexivity of `LabelDominates`. -/
theorem labelDominates_refl {n : ℕ} (L : Label n) : LabelDominates L L :=
  ⟨le_rfl, fun _ => le_rfl⟩

private lemma labelDominates_trans {n : ℕ} {L₁ L₂ L₃ : Label n}
    (h₁₂ : LabelDominates L₁ L₂) (h₂₃ : LabelDominates L₂ L₃) : LabelDominates L₁ L₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun i => (h₁₂.2 i).trans (h₂₃.2 i)⟩

/-- Bridge from pairwise irreducibility under `LabelDominates` to `Multiobjective.IsEfficient`. -/
theorem isEfficient_label_of_nondom {n : ℕ} {S : Set (Label n)} {L : Label n} (hLS : L ∈ S)
    (hnondom : ∀ L' ∈ S, LabelDominates L' L → L' = L) :
    Multiobjective.IsEfficient S labelCriteria L :=
  Multiobjective.isEfficient_iff_eq_of_le.mpr ⟨hLS, fun L' hL'S hle =>
    congrArg labelCriteria (hnondom L' hL'S (labelDominates_iff_le.mpr hle))⟩

/-- Insert label `L` into a pairwise nondominated accumulator list, pruning dominated labels. -/
noncomputable def insertLabel {n : ℕ} (L : Label n) (acc : List (Label n)) : List (Label n) := by
  classical
  exact if ∃ L' ∈ acc, LabelDominates L' L then acc
    else L :: acc.filter (fun L' => ¬ LabelDominates L L')

/-- Prune a label list `ls` to a pairwise nondominated subset covering all of `ls`. -/
noncomputable def pruneLabels {n : ℕ} (ls : List (Label n)) : List (Label n) :=
  ls.foldr insertLabel []

private lemma insertLabel_inv {n : ℕ} (L : Label n) (acc : List (Label n))
    (hnd : ∀ a ∈ acc, ∀ b ∈ acc, LabelDominates a b → a = b) (hnodup : acc.Nodup) :
    (∀ a ∈ insertLabel L acc, a = L ∨ a ∈ acc) ∧
    (∀ a ∈ insertLabel L acc, ∀ b ∈ insertLabel L acc, LabelDominates a b → a = b) ∧
    (insertLabel L acc).Nodup ∧
    (∃ L' ∈ insertLabel L acc, LabelDominates L' L) ∧
    (∀ b ∈ acc, ∃ L' ∈ insertLabel L acc, LabelDominates L' b) := by
  classical
  dsimp only [insertLabel]; split_ifs with hex
  · exact ⟨fun _ ha => Or.inr ha, hnd, hnodup, hex, fun b hb => ⟨b, hb, labelDominates_refl b⟩⟩
  · refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_, List.nodup_cons.mpr ⟨fun ha => ?_,
      hnodup.filter _⟩, ⟨L, List.mem_cons_self, labelDominates_refl L⟩, fun b hb => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | hat
      exacts [Or.inl rfl, Or.inr (List.mem_filter.mp hat).1]
    · rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · exact absurd hab (of_decide_eq_true (List.mem_filter.mp hbt).2)
      · exact absurd ⟨a, (List.mem_filter.mp hat).1, hab⟩ hex
      · exact hnd a (List.mem_filter.mp hat).1 b (List.mem_filter.mp hbt).1 hab
    · exact absurd (labelDominates_refl L) (of_decide_eq_true (List.mem_filter.mp ha).2)
    · by_cases hLb : LabelDominates L b
      · exact ⟨L, List.mem_cons_self, hLb⟩
      · exact ⟨b, List.mem_cons_of_mem L (List.mem_filter.mpr ⟨hb, decide_eq_true hLb⟩),
          labelDominates_refl b⟩

/-- Combined correctness invariant of `pruneLabels`: subset, dominance cover, pairwise
non-dominance, and `Nodup`. -/
theorem pruneLabels_spec {n : ℕ} (ls : List (Label n)) :
    (∀ L ∈ pruneLabels ls, L ∈ ls) ∧
    (∀ L₂ ∈ ls, ∃ L₁ ∈ pruneLabels ls, LabelDominates L₁ L₂) ∧
    (∀ L₁ ∈ pruneLabels ls, ∀ L₂ ∈ pruneLabels ls, LabelDominates L₁ L₂ → L₁ = L₂) ∧
    (pruneLabels ls).Nodup := by
  induction ls with
  | nil => simp [pruneLabels]
  | cons a t ih =>
    obtain ⟨ih_sub, ih_dom, ih_nd, ih_nodup⟩ := ih
    have hinv := insertLabel_inv a (pruneLabels t) ih_nd ih_nodup
    change (∀ L ∈ insertLabel a (pruneLabels t), L ∈ a :: t) ∧
      (∀ L₂ ∈ a :: t, ∃ L₁ ∈ insertLabel a (pruneLabels t), LabelDominates L₁ L₂) ∧
      (∀ L₁ ∈ insertLabel a (pruneLabels t),
        ∀ L₂ ∈ insertLabel a (pruneLabels t), LabelDominates L₁ L₂ → L₁ = L₂) ∧
      (insertLabel a (pruneLabels t)).Nodup
    refine ⟨fun L hL => ?_, fun L₂ hL₂ => ?_, hinv.2.1, hinv.2.2.1⟩
    · rcases hinv.1 L hL with rfl | hLt
      exacts [List.mem_cons_self, List.mem_cons_of_mem a (ih_sub L hLt)]
    · rcases List.mem_cons.mp hL₂ with rfl | hL₂t
      · exact hinv.2.2.2.1
      · obtain ⟨L₁, hL₁t, hdom⟩ := ih_dom L₂ hL₂t
        obtain ⟨L₀, hL₀, hdom₀⟩ := hinv.2.2.2.2 L₁ hL₁t
        exact ⟨L₀, hL₀, labelDominates_trans hdom₀ hdom⟩

/-- Every surviving label in `pruneLabels ls` is Pareto efficient (`Multiobjective.IsEfficient`). -/
theorem pruneLabels_isEfficient {n : ℕ} (ls : List (Label n)) {L : Label n}
    (hL : L ∈ pruneLabels ls) :
    Multiobjective.IsEfficient {x | x ∈ pruneLabels ls} labelCriteria L :=
  isEfficient_label_of_nondom hL fun L' hL' hdom =>
    (pruneLabels_spec ls).2.2.1 L' hL' L hL hdom

/-- All `(gasIdx, dwellIdx)` actions at layer `j`. -/
def MenuInstance.layerActions {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (j : Fin mi.mDepths) : List (Fin (mi.gCard j) × Fin (mi.mCard j)) :=
  (List.finRange (mi.gCard j)).flatMap fun gIdx =>
    (List.finRange (mi.mCard j)).map fun dIdx => (gIdx, dIdx)

private lemma layerActions_length {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (j : Fin mi.mDepths) :
    (mi.layerActions j).length = mi.gCard j * mi.mCard j := by
  simp [MenuInstance.layerActions, List.length_flatMap]

private lemma mem_layerActions {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (j : Fin mi.mDepths) (act : Fin (mi.gCard j) × Fin (mi.mCard j)) :
    act ∈ mi.layerActions j := by
  simp only [MenuInstance.layerActions, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨act.1, act.2, rfl⟩

/-- Single-layer label transition for scalarization weight `λ`. -/
@[expose] noncomputable def MenuInstance.stepLabel {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) (L : Label m.n) : Label m.n :=
  (L.1 + mi.layerDuration j act + lam * mi.layerRunningRisk j act L.2, mi.layerFlow j act L.2)

/-- Definitional equality for `MenuInstance.stepLabel`. -/
theorem MenuInstance.stepLabel_def {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j)) (L : Label m.n) :
    mi.stepLabel lam j act L =
      (L.1 + mi.layerDuration j act + lam * mi.layerRunningRisk j act L.2,
        mi.layerFlow j act L.2) := rfl

/-- Evaluate `t` steps starting from layer `k` on label `L` along plan `π`. -/
@[expose] noncomputable def MenuInstance.evalLabelsFrom {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (π : MenuPlan mi) (k : ℕ) (L : Label m.n) : ℕ → Label m.n
  | 0 => L
  | t + 1 =>
      if h : t + k < mi.mDepths then
        mi.stepLabel lam ⟨t + k, h⟩ (π ⟨t + k, h⟩) (mi.evalLabelsFrom lam π k L t)
      else mi.evalLabelsFrom lam π k L t

/-- One-layer label expansion across all `G_j * M_j` actions. -/
noncomputable def MenuInstance.expandLayer {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (j : Fin mi.mDepths) (ls : List (Label m.n)) :
    List (Label m.n) :=
  ls.flatMap fun L => (mi.layerActions j).map fun act => mi.stepLabel lam j act L

private lemma expandLayer_length {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (j : Fin mi.mDepths) (ls : List (Label m.n)) :
    (mi.expandLayer lam j ls).length = ls.length * (mi.gCard j * mi.mCard j) := by
  simp [MenuInstance.expandLayer, List.length_flatMap, layerActions_length]

/-- Exact unpruned label set at layer `k ≤ mi.mDepths`. -/
noncomputable def exactLayerLabels {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) : ℕ → List (Label m.n)
  | 0 => [(0, m.pInit)]
  | k + 1 =>
      if h : k < mi.mDepths then mi.expandLayer lam ⟨k, h⟩ (exactLayerLabels mi lam k)
      else exactLayerLabels mi lam k

/-- Pruned nondominated label frontier at layer `k ≤ mi.mDepths`. -/
noncomputable def prunedLayerLabels {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) : ℕ → List (Label m.n)
  | 0 => [(0, m.pInit)]
  | k + 1 =>
      if h : k < mi.mDepths then
        pruneLabels (mi.expandLayer lam ⟨k, h⟩ (prunedLayerLabels mi lam k))
      else prunedLayerLabels mi lam k

/-- Recursive step equation for `prunedLayerLabels` at layer `k < mi.mDepths`. -/
theorem prunedLayerLabels_succ {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) {k : ℕ} (hk : k < mi.mDepths) :
    prunedLayerLabels mi lam (k + 1) =
      pruneLabels (mi.expandLayer lam ⟨k, hk⟩ (prunedLayerLabels mi lam k)) := by
  change (if h : k < mi.mDepths then
    pruneLabels (mi.expandLayer lam ⟨k, h⟩ (prunedLayerLabels mi lam k))
    else prunedLayerLabels mi lam k) = _
  simp only [hk, dite_true]

/-- **Dominance pruning soundness (`thm:labels`, part 1)**: if `L₁` dominates `L₂` at layer `k`
(`L₁.2 ∈ ODE.nonnegOrthant`) and `0 ≤ λ`, then any common suffix schedule `π` preserves dominance
and yields terminal scalarized cost `≤`. -/
theorem label_dominance_suffix_sound {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) {lam : ℝ} (hlam : 0 ≤ lam) (π : MenuPlan mi) (k : ℕ)
    {L₁ L₂ : Label m.n} (hL₁_nonneg : L₁.2 ∈ ODE.nonnegOrthant (Fin m.n))
    (hdom : LabelDominates L₁ L₂) :
    ∀ t : ℕ, (mi.evalLabelsFrom lam π k L₁ t).2 ∈ ODE.nonnegOrthant (Fin m.n) ∧
      LabelDominates (mi.evalLabelsFrom lam π k L₁ t) (mi.evalLabelsFrom lam π k L₂ t) ∧
      (mi.evalLabelsFrom lam π k L₁ t).1 + lam * m.psi (mi.evalLabelsFrom lam π k L₁ t).2 ≤
        (mi.evalLabelsFrom lam π k L₂ t).1 + lam * m.psi (mi.evalLabelsFrom lam π k L₂ t).2 := by
  intro t; induction t with
  | zero =>
    exact ⟨hL₁_nonneg, hdom, add_le_add hdom.1
      (mul_le_mul_of_nonneg_left (m.hpsi_mono _ _ hL₁_nonneg hdom.2) hlam)⟩
  | succ t ih =>
    obtain ⟨ih_nn, ih_dom, ih_cost⟩ := ih
    dsimp only [MenuInstance.evalLabelsFrom]
    split_ifs with htk
    · have hnn' := layerFlow_mem_nonnegOrthant mi ⟨t + k, htk⟩ (π ⟨t + k, htk⟩) ih_nn
      have hdom' : LabelDominates
          (mi.stepLabel lam ⟨t + k, htk⟩ (π ⟨t + k, htk⟩) (mi.evalLabelsFrom lam π k L₁ t))
          (mi.stepLabel lam ⟨t + k, htk⟩ (π ⟨t + k, htk⟩) (mi.evalLabelsFrom lam π k L₂ t)) :=
        ⟨add_le_add (add_le_add ih_dom.1 le_rfl)
          (mul_le_mul_of_nonneg_left (layerRunningRisk_mono mi ⟨t + k, htk⟩ _ ih_dom.2) hlam),
          layerFlow_mono mi ⟨t + k, htk⟩ _ ih_dom.2⟩
      exact ⟨hnn', hdom', add_le_add hdom'.1
        (mul_le_mul_of_nonneg_left (m.hpsi_mono _ _ hnn' hdom'.2) hlam)⟩
    · exact ⟨ih_nn, ih_dom, ih_cost⟩

/-- Prefix evaluation identity relating `evalLabelsFrom` from `(0, P^0)` to `planTissueSeq`. -/
theorem evalLabelsFrom_zero_plan {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (π : MenuPlan mi) (k : ℕ) (hk : k ≤ mi.mDepths) :
    (mi.evalLabelsFrom lam π 0 (0, m.pInit) k).1 +
      lam * m.psi (mi.evalLabelsFrom lam π 0 (0, m.pInit) k).2 =
    (∑ j : Fin mi.mDepths, if j.1 < k then mi.layerDuration j (π j) else 0) +
      lam * ((∑ j : Fin mi.mDepths, if j.1 < k then
        mi.layerRunningRisk j (π j) (mi.planTissueSeq π j.1) else 0) +
        m.psi (mi.planTissueSeq π k)) ∧
    (mi.evalLabelsFrom lam π 0 (0, m.pInit) k).2 = mi.planTissueSeq π k := by
  induction k with
  | zero =>
    have h0 : mi.planTissueSeq π 0 = m.pInit := rfl
    simp [MenuInstance.evalLabelsFrom, h0]
  | succ k ih =>
    have hk_lt : k < mi.mDepths := hk
    obtain ⟨ih1, ih2⟩ := ih hk_lt.le
    have hev : mi.evalLabelsFrom lam π 0 (0, m.pInit) (k + 1) =
        mi.stepLabel lam ⟨k, hk_lt⟩ (π ⟨k, hk_lt⟩) (mi.evalLabelsFrom lam π 0 (0, m.pInit) k) := by
      dsimp only [MenuInstance.evalLabelsFrom]; rw [Nat.add_zero]; split_ifs; rfl
    have htis : mi.planTissueSeq π (k + 1) =
        mi.layerFlow ⟨k, hk_lt⟩ (π ⟨k, hk_lt⟩) (mi.planTissueSeq π k) := by
      rw [MenuInstance.planTissueSeq_def]; exact exactSeq_succ _ m.pInit hk_lt
    rw [hev, htis, MenuInstance.stepLabel, ih2]
    refine ⟨?_, rfl⟩
    rw [ih2] at ih1
    rw [sum_lt_succ _ hk_lt, sum_lt_succ _ hk_lt]; dsimp only at ih1 ⊢; linear_combination ih1

/-- Correspondence between `exactLayerLabels` and `MenuPlan` evaluations at layer `k ≤ mDepths`. -/
theorem exactLayerLabels_iff_exists_plan {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (k : ℕ) (hk : k ≤ mi.mDepths) (L : Label m.n) :
    L ∈ exactLayerLabels mi lam k ↔
      ∃ π : MenuPlan mi, mi.evalLabelsFrom lam π 0 (0, m.pInit) k = L := by
  induction k generalizing L with
  | zero =>
    simp only [exactLayerLabels, List.mem_singleton, MenuInstance.evalLabelsFrom]
    exact ⟨fun h => ⟨fun j => (⟨0, mi.hgCard j⟩, ⟨0, mi.hmCard j⟩), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | succ k ih =>
    have hk_lt : k < mi.mDepths := hk
    simp only [exactLayerLabels, hk_lt, dite_true, MenuInstance.expandLayer, List.mem_flatMap,
      List.mem_map]
    constructor
    · rintro ⟨L₀, hL₀, act, -, hstep⟩
      obtain ⟨π₀, rfl⟩ := (ih hk_lt.le L₀).mp hL₀
      let π : MenuPlan mi := fun j => if hj : j = ⟨k, hk_lt⟩ then hj ▸ act else π₀ j
      refine ⟨π, ?_⟩
      have hpre : ∀ t ≤ k, mi.evalLabelsFrom lam π 0 (0, m.pInit) t =
          mi.evalLabelsFrom lam π₀ 0 (0, m.pInit) t := by
        intro t ht; induction t with
        | zero => rfl
        | succ t ih' =>
          have ht_lt : t < mi.mDepths := Nat.lt_trans ht hk_lt
          have hne : (⟨t, ht_lt⟩ : Fin mi.mDepths) ≠ ⟨k, hk_lt⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [MenuInstance.evalLabelsFrom]; rw [Nat.add_zero]
          split_ifs
          rw [ih' (Nat.le_of_lt ht)]; simp [π, hne]
      have hcur : mi.evalLabelsFrom lam π 0 (0, m.pInit) (k + 1) =
          mi.stepLabel lam ⟨k, hk_lt⟩ (π ⟨k, hk_lt⟩)
            (mi.evalLabelsFrom lam π 0 (0, m.pInit) k) := by
        dsimp only [MenuInstance.evalLabelsFrom]; rw [Nat.add_zero]; split_ifs; rfl
      rw [hcur, hpre k le_rfl]; simpa [π] using hstep
    · rintro ⟨π, rfl⟩
      refine ⟨mi.evalLabelsFrom lam π 0 (0, m.pInit) k, (ih hk_lt.le _).mpr ⟨π, rfl⟩,
        π ⟨k, hk_lt⟩, mem_layerActions mi ⟨k, hk_lt⟩ _, ?_⟩
      dsimp only [MenuInstance.evalLabelsFrom]; rw [Nat.add_zero]; split_ifs; rfl

/-- **Exactness of pruned label-setting DP (`thm:labels`, part 2)**: for `λ ≥ 0`, every surviving
label realizes a menu plan, every menu plan is dominated by a surviving label, and the minimum
terminal scalarized cost over `prunedLayerLabels` equals the minimum over all menu plans. -/
theorem prunedLayerLabels_exact {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ k ≤ mi.mDepths, ∀ L ∈ prunedLayerLabels mi lam k,
      L ∈ exactLayerLabels mi lam k ∧ L.2 ∈ ODE.nonnegOrthant (Fin m.n)) ∧
    (∀ k ≤ mi.mDepths, ∀ L₂ ∈ exactLayerLabels mi lam k,
      ∃ L₁ ∈ prunedLayerLabels mi lam k, LabelDominates L₁ L₂) ∧
    (∀ π : MenuPlan mi, ∃ L ∈ prunedLayerLabels mi lam mi.mDepths,
      L.1 + lam * m.psi L.2 ≤ mi.planScalarCost lam π) ∧
    (∀ L ∈ prunedLayerLabels mi lam mi.mDepths,
      ∃ π : MenuPlan mi, mi.planScalarCost lam π = L.1 + lam * m.psi L.2) := by
  have hinv : ∀ k ≤ mi.mDepths,
      (∀ L ∈ prunedLayerLabels mi lam k,
        L ∈ exactLayerLabels mi lam k ∧ L.2 ∈ ODE.nonnegOrthant (Fin m.n)) ∧
      (∀ L₂ ∈ exactLayerLabels mi lam k,
        ∃ L₁ ∈ prunedLayerLabels mi lam k, LabelDominates L₁ L₂) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨fun L hL => ?_, fun L₂ hL₂ => ⟨L₂, hL₂, labelDominates_refl L₂⟩⟩
      simp only [prunedLayerLabels, List.mem_singleton] at hL; subst hL
      exact ⟨by simp [exactLayerLabels], m.hpInit_nonneg⟩
    | succ k ih =>
      have hk_lt : k < mi.mDepths := hk
      obtain ⟨ih_sub, ih_dom⟩ := ih hk_lt.le
      simp only [prunedLayerLabels, exactLayerLabels, hk_lt, dite_true]
      refine ⟨fun L hL => ?_, fun L₂ hL₂ => ?_⟩
      · have hmem := (pruneLabels_spec _).1 L hL
        simp only [MenuInstance.expandLayer, List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨L₀, hL₀, act, hact, rfl⟩
        obtain ⟨hL₀_ex, hL₀_nn⟩ := ih_sub L₀ hL₀
        exact ⟨by simp only [MenuInstance.expandLayer, List.mem_flatMap, List.mem_map]
                  exact ⟨L₀, hL₀_ex, act, hact, rfl⟩,
          layerFlow_mem_nonnegOrthant mi ⟨k, hk_lt⟩ act hL₀_nn⟩
      · simp only [MenuInstance.expandLayer, List.mem_flatMap, List.mem_map] at hL₂
        rcases hL₂ with ⟨L₀, hL₀_ex, act, hact, rfl⟩
        obtain ⟨L₁₀, hL₁₀_pr, hdom₀⟩ := ih_dom L₀ hL₀_ex
        let L_cand := mi.stepLabel lam ⟨k, hk_lt⟩ act L₁₀
        have hcand_mem : L_cand ∈ mi.expandLayer lam ⟨k, hk_lt⟩ (prunedLayerLabels mi lam k) := by
          simp only [MenuInstance.expandLayer, List.mem_flatMap, List.mem_map]
          exact ⟨L₁₀, hL₁₀_pr, act, hact, rfl⟩
        obtain ⟨L₁, hL₁_pr, hdom₁⟩ := (pruneLabels_spec _).2.1 L_cand hcand_mem
        exact ⟨L₁, hL₁_pr, labelDominates_trans hdom₁ ⟨add_le_add (add_le_add hdom₀.1 le_rfl)
          (mul_le_mul_of_nonneg_left (layerRunningRisk_mono mi ⟨k, hk_lt⟩ act hdom₀.2) hlam),
          layerFlow_mono mi ⟨k, hk_lt⟩ act hdom₀.2⟩⟩
  have hcost_eq (π : MenuPlan mi) : mi.planScalarCost lam π =
      (mi.evalLabelsFrom lam π 0 (0, m.pInit) mi.mDepths).1 +
        lam * m.psi (mi.evalLabelsFrom lam π 0 (0, m.pInit) mi.mDepths).2 := by
    rw [(evalLabelsFrom_zero_plan mi lam π mi.mDepths le_rfl).1]
    simp only [MenuInstance.planScalarCost_def, MenuInstance.planDuration_def,
      MenuInstance.planExactRisk_def, exactPathRisk_def, MenuInstance.planTissueSeq_def]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => (ite_eq_left_iff.mpr fun h => absurd j.2 h).symm
    · congr 2
      exact Finset.sum_congr rfl fun j _ => (ite_eq_left_iff.mpr fun h => absurd j.2 h).symm
  obtain ⟨hsub, hdom⟩ := hinv mi.mDepths le_rfl
  refine ⟨fun k hk => (hinv k hk).1, fun k hk => (hinv k hk).2, fun π => ?_, fun L hL => ?_⟩
  · obtain ⟨L, hL_pr, hdomL⟩ := hdom _
      ((exactLayerLabels_iff_exists_plan mi lam mi.mDepths le_rfl _).mpr ⟨π, rfl⟩)
    rw [hcost_eq π]
    exact ⟨L, hL_pr, add_le_add hdomL.1
      (mul_le_mul_of_nonneg_left (m.hpsi_mono _ _ (hsub L hL_pr).2 hdomL.2) hlam)⟩
  · obtain ⟨π, hπ⟩ := (exactLayerLabels_iff_exists_plan mi lam mi.mDepths le_rfl L).mp (hsub L hL).1
    exact ⟨π, by rw [hcost_eq π, hπ]⟩

/-- Total transition work of Lagrangian label setting across all layers. -/
noncomputable def labelSettingWork {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) : ℕ :=
  ∑ j : Fin mi.mDepths, (mi.expandLayer lam j (prunedLayerLabels mi lam j.1)).length

/-- **Label-setting runtime bound (`thm:labels`, part 3)**: when every layer has at most `L_max`
surviving nondominated labels, total transitions are at most `(∑ j, G_j * M_j) * L_max`. -/
theorem labelSetting_work_bound {G : Type*} {m : DecompressionModel G}
    (mi : MenuInstance m) (lam : ℝ) (L_max : ℕ)
    (hL : ∀ j : Fin mi.mDepths, (prunedLayerLabels mi lam j.1).length ≤ L_max) :
    labelSettingWork mi lam ≤ (∑ j : Fin mi.mDepths, mi.gCard j * mi.mCard j) * L_max := by
  calc labelSettingWork mi lam
    _ = ∑ j : Fin mi.mDepths, (prunedLayerLabels mi lam j.1).length * (mi.gCard j * mi.mCard j) :=
      Finset.sum_congr rfl fun j _ => expandLayer_length mi lam j _
    _ ≤ ∑ j : Fin mi.mDepths, L_max * (mi.gCard j * mi.mCard j) :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hL j)
    _ = (∑ j : Fin mi.mDepths, mi.gCard j * mi.mCard j) * L_max := by
      rw [← Finset.mul_sum, mul_comm]

end LabelSetting

end Papers.arxiv_2510_17551
end
