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
public import Papers.arxiv_2504_15885.KnapsackBBState

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Vector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Left-Turn Depth Bound and Polynomial Node-Count Bound for Multi-Knapsack Branch-and-Bound

Formalization in Lean with standard axioms of the path fraction lower bound, the root-to-node
left-turn depth bound $c_{\alpha, m}$, the polynomial processed-node complexity bound, and a
non-degenerate 4-item, 2-knapsack benchmark witness for $A^{\mathrm{knap}}_\alpha$ from Encz,
Mastrolilli, and Vercesi (`arXiv:2504.15885v3`, Section 2.2).

## Main declarations

- **Path fraction and left-turn depth bounds**: `knapPath_fraction_lb`, `knapLeftTurnBound`,
  `ReachableBBState`, `IsKnapBBTreeNode`, `knapBB_leftTurns_le`.
- **Polynomial node-count complexity**: `knapBB_processedNodes_le`,
  `knapBB_processedNodes_le_of_pos`.
- **Benchmark witness**: `benchmarkKnapC`, `benchmarkKnapW`, `benchmarkKnapP`,
  `benchmark_knapBB_witness`.
-/

public section

namespace Papers.arxiv_2504_15885

open Finset

/-! ### Path Fraction Lower Bound and Left-Turn Depth Bound -/

section LeftTurnBound

/-- Algebraic lower bound on the fixed-to-total ratio `f_L` along a root-to-node path with `L`
left-turns: when `SUB(v_L) ≤ SUB(v_t)` and each pivot ratio satisfies
`p_{j_t} / SUB(v_t) ≥ min (1 / (m + 1)) ((1 / m) * (1 - r_t))` with `r_t < α`, we have
`f_L ≥ ((L - 1) * δ) / (1 + (L - 1) * δ)` where `δ = min (1 / (m + 1)) ((1 / m) * (1 - α))`.
-/
theorem knapPath_fraction_lb {m L : ℕ} (hm : 0 < m) (hL : 1 ≤ L) {α : ℝ} (hα : α < 1)
    (subUB r pCrit : Fin L → ℝ)
    (hsub_pos : 0 < subUB ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩)
    (hsub_mono : ∀ t : Fin L, subUB ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ ≤ subUB t)
    (hp_nn : ∀ t : Fin L, 0 ≤ pCrit t)
    (hr_lt : ∀ t : Fin L, r t < α)
    (hcrit : ∀ t : Fin L,
      pCrit t / subUB t ≥ min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - r t))) :
    let last : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
    let sL : ℝ := ∑ t : Fin (L - 1),
      pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le L 1)⟩ / subUB last
    let fL : ℝ := sL / (1 + sL)
    let δ : ℝ := min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - α))
    fL ≥ (((L : ℝ) - 1) * δ) / (1 + ((L : ℝ) - 1) * δ) := by
  intro last sL fL δ
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hL1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hL)
  have ha_nn : 0 ≤ ((L : ℝ) - 1) * δ := mul_nonneg hL1_nn hδ_pos.le
  have hterm : ∀ t : Fin (L - 1),
      δ ≤ pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le L 1)⟩ / subUB last := by
    intro t
    let t' : Fin L := ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le L 1)⟩
    have h1 : δ ≤ min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - r t')) :=
      min_le_min le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hr_lt t').le 1) (by positivity))
    exact le_trans h1 (le_trans (hcrit t')
      (div_le_div_of_nonneg_left (hp_nn t') hsub_pos (hsub_mono t')))
  have hsL_ge : ((L : ℝ) - 1) * δ ≤ sL := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ (Finset.univ : Finset (Fin (L - 1)))) ↦ hterm t
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - (1 : ℕ) := Nat.cast_sub hL
    simp only [Nat.cast_one] at hcast
    rwa [hcast] at hsum
  have hb_nn : 0 ≤ sL := le_trans ha_nn hsL_ge
  change (((L : ℝ) - 1) * δ) / (1 + ((L : ℝ) - 1) * δ) ≤ sL / (1 + sL)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Explicit upper bound `⌊1 + max(mα/(1-α)^2, (m+1)/(1-α))⌋` on the number of left-turns
along any root-to-node path in the branching tree of `A^{knap}_α`. -/
noncomputable def knapLeftTurnBound (α : ℝ) (m : ℕ) : ℕ :=
  Nat.floor (1 + max ((m : ℝ) * α / (1 - α) ^ 2) (((m : ℝ) + 1) / (1 - α)))

/-- Inductive predicate capturing states reachable along an execution of `A^{knap}_α`. -/
inductive ReachableBBState {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ) :
    KnapBBState n m → Prop
  | init : ReachableBBState C w p α (initKnapBBState C w p)
  | step {s : KnapBBState n m} (hreach : ReachableBBState C w p α s)
      (hne : s.queue ≠ []) (hgap : s.hlb < α * s.hub) :
      ReachableBBState C w p α (knapBBStep C w p s)

/-- Inductive predicate characterizing nodes generated in the branching tree of `A^{knap}_α`. -/
inductive IsKnapBBTreeNode {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ) :
    KnapNode n m → Prop
  | root : IsKnapBBTreeNode C w p α (mkKnapNode C w p [] ∅)
  | child {s : KnapBBState n m} (hreach : ReachableBBState C w p α s)
      (hne : s.queue ≠ []) (hgap : s.hlb < α * s.hub)
      {v : KnapNode n m} {rest : List (KnapNode n m)}
      (hpop : popBestNode s.queue = some (v, rest))
      {c : KnapNode n m} (hc : c ∈ expandKnapChildren C w p v) :
      IsKnapBBTreeNode C w p α c

private inductive LeftTurnChain {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ) :
    List (Fin n × Fin m) → ℝ → Prop
  | nil (bound : ℝ) : LeftTurnChain C w p α [] bound
  | cons {inc : List (Fin n × Fin m)}
      (v : KnapNode n m) (hv_val : ValidKnapNode C w p v)
      (hv_inc : v.inc = inc)
      (hprev : LeftTurnChain C w p α inc v.subUB)
      (hv_gap : v.lb < α * v.ub)
      {jStar : Fin n} (hv_br : v.branchItem? = some jStar)
      (i : Fin m) {bound : ℝ} (hle : bound ≤ v.subUB) :
      LeftTurnChain C w p α ((jStar, i) :: inc) bound

private lemma LeftTurnChain.mono {n m : ℕ} {C : Fin m → ℕ} {w p : Fin n → ℕ} {α : ℝ}
    {inc : List (Fin n × Fin m)} {s₁ s₂ : ℝ}
    (h : LeftTurnChain C w p α inc s₁) (hle : s₂ ≤ s₁) :
    LeftTurnChain C w p α inc s₂ := by
  cases h with
  | nil _ => exact LeftTurnChain.nil s₂
  | cons v hv_val hv_inc hprev hv_gap hv_br i hle' =>
    exact LeftTurnChain.cons v hv_val hv_inc hprev hv_gap hv_br i (le_trans hle hle')

private lemma leftTurnChain_extract {n m : ℕ}
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {inc : List (Fin n × Fin m)} {bound : ℝ}
    (hchain : LeftTurnChain C w p α inc bound) :
    ∃ subUB r pCrit : Fin inc.length → ℝ,
      (∀ t : Fin inc.length, bound ≤ subUB t) ∧
      (∀ t : Fin inc.length, 0 < subUB t) ∧
      (∀ t₁ t₂ : Fin inc.length, t₁ ≤ t₂ → subUB t₂ ≤ subUB t₁) ∧
      (∀ t : Fin inc.length, 0 ≤ pCrit t) ∧
      (∀ t : Fin inc.length, 1 / ((m : ℝ) + 1) ≤ r t ∧ r t < α) ∧
      (∀ t : Fin inc.length,
        pCrit t / subUB t ≥ min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - r t))) ∧
      (∑ t : Fin inc.length, pCrit t = (fixedProfitNat p inc : ℝ)) ∧
      (∀ hpos : 1 ≤ inc.length,
        let last : Fin inc.length := ⟨inc.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
        let sL : ℝ := ∑ t : Fin (inc.length - 1),
          pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le inc.length 1)⟩ / subUB last
        r last + (1 - r last) * (sL / (1 + sL)) < α) := by
  induction hchain with
  | nil bound =>
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t,
      by simp, fun hpos ↦ by simp at hpos⟩
  | @cons inc' v hv_val hv_inc hprev hv_gap jStar hv_br i bound hle ih =>
    have hv_lb_nn : 0 ≤ v.lb := lb_nonneg_of_validKnapNode C w p hv_val
    have hv_ub_pos : 0 < v.ub := pos_of_mul_pos_right (lt_of_le_of_lt hv_lb_nn hv_gap) hα0.le
    have hv_lb_lt_ub : v.lb < v.ub :=
      lt_trans hv_gap (mul_lt_of_lt_one_left hv_ub_pos hα1)
    obtain ⟨jV, hjV_br, _, hv_subUB_pos, hv_r_ge, hv_crit⟩ :=
      branchItem?_spec_of_lb_lt_ub C w p hv_val hv_lb_lt_ub
    obtain rfl : jV = jStar := Option.some.inj (hjV_br.symm.trans hv_br)
    obtain ⟨subUB', r', pCrit', hbound', hpos', hmono', hp', hr', hcrit', hsum', _⟩ := ih
    let k := inc'.length
    let F : ℝ := (fixedProfitNat p inc' : ℝ)
    let S : ℝ := F / v.subUB
    let rv : ℝ := v.subLB / v.subUB
    have hF_nn : 0 ≤ F := Nat.cast_nonneg _
    have hS_nn : 0 ≤ S := div_nonneg hF_nn hv_subUB_pos.le
    have hv_eq := ((validKnapNode_iff C w p v).mp hv_val).1
    have hub_eq : v.ub = v.subUB + F := by rw [hv_eq, mkKnapNode_ub, hv_inc]
    have hlb_eq : v.lb = v.subLB + F := by rw [hv_eq, mkKnapNode_lb, hv_inc]
    have hsub_lt : v.subLB < v.subUB := by linarith
    have hrv_lt1 : rv < 1 := (div_lt_one hv_subUB_pos).mpr hsub_lt
    have hrv_S : rv + S < α * (1 + S) := by
      have h1 : (rv + S) * v.subUB < α * (1 + S) * v.subUB := by
        have hrv_mul : rv * v.subUB = v.subLB := div_mul_cancel₀ _ hv_subUB_pos.ne'
        have hS_mul : S * v.subUB = F := div_mul_cancel₀ _ hv_subUB_pos.ne'
        calc (rv + S) * v.subUB
            = rv * v.subUB + S * v.subUB := add_mul _ _ _
          _ = v.lb := by rw [hrv_mul, hS_mul, ← hlb_eq]
          _ < α * v.ub := hv_gap
          _ = α * (v.subUB + S * v.subUB) := by rw [hub_eq, hS_mul]
          _ = α * (1 + S) * v.subUB := by ring
      exact lt_of_mul_lt_mul_right h1 hv_subUB_pos.le
    have hfrac_lt : rv + (1 - rv) * (S / (1 + S)) < α := by
      have h1S : 0 < 1 + S := by linarith
      have heq : rv + (1 - rv) * (S / (1 + S)) = (rv + S) / (1 + S) := by
        field_simp; ring
      rw [heq, div_lt_iff₀ h1S]
      exact hrv_S
    have hrv_lt : rv < α := by
      have hnonneg : 0 ≤ (1 - rv) * (S / (1 + S)) :=
        mul_nonneg (sub_nonneg.mpr hrv_lt1.le) (div_nonneg hS_nn (by linarith))
      linarith
    let subUB : Fin (k + 1) → ℝ := fun t ↦ if h : t.1 < k then subUB' ⟨t.1, h⟩ else v.subUB
    let r : Fin (k + 1) → ℝ := fun t ↦ if h : t.1 < k then r' ⟨t.1, h⟩ else rv
    let pCrit : Fin (k + 1) → ℝ := fun t ↦ if h : t.1 < k then pCrit' ⟨t.1, h⟩ else (p jV : ℝ)
    refine ⟨subUB, r, pCrit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; dsimp only [subUB]
      split_ifs with h
      · exact le_trans hle (hbound' ⟨t.1, h⟩)
      · exact hle
    · intro t; dsimp only [subUB]
      split_ifs with h
      · exact hpos' ⟨t.1, h⟩
      · exact hv_subUB_pos
    · intro t₁ t₂ ht; dsimp only [subUB]
      by_cases h1 : t₁.1 < k <;> by_cases h2 : t₂.1 < k <;> simp only [h1, h2, ↓reduceDIte]
      · exact hmono' ⟨t₁.1, h1⟩ ⟨t₂.1, h2⟩ ht
      · exact hbound' ⟨t₁.1, h1⟩
      · have ht_val : t₁.1 ≤ t₂.1 := ht; omega
      · exact le_rfl
    · intro t; dsimp only [pCrit]
      split_ifs with h
      · exact hp' ⟨t.1, h⟩
      · exact Nat.cast_nonneg _
    · intro t; dsimp only [r]
      split_ifs with h
      · exact hr' ⟨t.1, h⟩
      · exact ⟨hv_r_ge, hrv_lt⟩
    · intro t; dsimp only [pCrit, subUB, r]
      split_ifs with h
      · exact hcrit' ⟨t.1, h⟩
      · exact hv_crit
    · change ∑ t : Fin (k + 1), pCrit t = (fixedProfitNat p ((jV, i) :: inc') : ℝ)
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ t : Fin k, pCrit t.castSucc = pCrit' t := fun t ↦ by
        simp only [pCrit, Fin.val_castSucc, t.isLt, ↓reduceDIte, Fin.eta]
      have hlast_p : pCrit (Fin.last k) = (p jV : ℝ) := by
        simp only [pCrit, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
      simp_rw [hcast]
      rw [hlast_p, hsum']
      simp [add_comm]
    · intro _
      have hlast_sub : subUB ⟨k, Nat.lt_succ_self k⟩ = v.subUB := by
        simp only [subUB, lt_self_iff_false, ↓reduceDIte]
      have hlast_r : r ⟨k, Nat.lt_succ_self k⟩ = rv := by
        simp only [r, lt_self_iff_false, ↓reduceDIte]
      have hsL_eq : (∑ t : Fin k,
          pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le (k + 1) 1)⟩ /
            subUB ⟨k, Nat.lt_succ_self k⟩) = S := by
        rw [hlast_sub]
        have hterm : ∀ t : Fin k,
            pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le (k + 1) 1)⟩ / v.subUB =
              pCrit' t / v.subUB := fun t ↦ by
          dsimp only [pCrit]
          split_ifs <;> [simp; omega]
        simp_rw [hterm, div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum', ← div_eq_mul_inv]
      change r ⟨k, Nat.lt_succ_self k⟩ + (1 - r ⟨k, Nat.lt_succ_self k⟩) *
        ((∑ t : Fin k, pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le (k + 1) 1)⟩ /
          subUB ⟨k, Nat.lt_succ_self k⟩) /
        (1 + ∑ t : Fin k, pCrit ⟨t.1, Nat.lt_of_lt_of_le t.isLt (Nat.sub_le (k + 1) 1)⟩ /
          subUB ⟨k, Nat.lt_succ_self k⟩)) < α
      rw [hlast_r, hsL_eq]
      exact hfrac_lt

private lemma leftTurnChain_length_le {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {inc : List (Fin n × Fin m)} {bound : ℝ}
    (hchain : LeftTurnChain C w p α inc bound) :
    inc.length ≤ knapLeftTurnBound α m := by
  rcases Nat.eq_zero_or_pos inc.length with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨subUB, r, pCrit, _, hsub_pos_all, hsub_mono_all, hp_nn, hr_bounds, hcrit, _, hlast⟩ :=
      leftTurnChain_extract C w p hα0 hα1 hchain
    have hL : 1 ≤ inc.length := hpos
    let last : Fin inc.length := ⟨inc.length - 1, Nat.sub_lt hL Nat.zero_lt_one⟩
    have hsub_pos : 0 < subUB last := hsub_pos_all last
    have hsub_mono : ∀ t : Fin inc.length, subUB last ≤ subUB t := fun t ↦
      hsub_mono_all t last (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt t.isLt))
    have hr_lt : ∀ t : Fin inc.length, r t < α := fun t ↦ (hr_bounds t).2
    have hf := knapPath_fraction_lb hm hL hα1 subUB r pCrit hsub_pos hsub_mono hp_nn hr_lt hcrit
    dsimp only at hf
    set δ : ℝ := min (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - α))
    set q : ℝ := (((inc.length : ℝ) - 1) * δ) / (1 + ((inc.length : ℝ) - 1) * δ)
    have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hL1_nn : (0 : ℝ) ≤ (inc.length : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hL)
    have hden_pos : 0 < 1 + ((inc.length : ℝ) - 1) * δ := by positivity
    have hr_last_lt1 : r last < 1 := lt_trans (hr_lt last) hα1
    have h1r_pos : 0 < 1 - r last := sub_pos.mpr hr_last_lt1
    have hq_lt_α : r last + (1 - r last) * q < α := by
      have h1 := mul_le_mul_of_nonneg_left hf h1r_pos.le
      have h2 := hlast hL
      dsimp only at h2
      linarith
    have h1q_eq : 1 - q = 1 / (1 + ((inc.length : ℝ) - 1) * δ) := by
      dsimp only [q]; field_simp; ring
    have h1q_pos : 0 < 1 - q := by rw [h1q_eq]; positivity
    have hr_nn : 0 ≤ r last := le_trans (by positivity) (hr_bounds last).1
    have hq_lt : q < α := by
      have hnonneg : 0 ≤ r last * (1 - q) := mul_nonneg hr_nn h1q_pos.le
      have heq : q + r last * (1 - q) = r last + (1 - r last) * q := by ring
      linarith
    have hX_lt : (1 - α) * (((inc.length : ℝ) - 1) * δ) < α := by
      have h1 : ((inc.length : ℝ) - 1) * δ < α * (1 + ((inc.length : ℝ) - 1) * δ) :=
        (div_lt_iff₀ hden_pos).mp hq_lt
      linarith
    have hL_real_lt : (inc.length : ℝ) <
        1 + max ((m : ℝ) * α / (1 - α) ^ 2) (((m : ℝ) + 1) / (1 - α)) := by
      rcases le_total (1 / ((m : ℝ) + 1)) ((1 / (m : ℝ)) * (1 - α)) with hcase | hcase
      · have hδ_eq : δ = 1 / ((m : ℝ) + 1) := min_eq_left hcase
        rw [hδ_eq] at hX_lt
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hmul1 : (1 - α) * ((inc.length : ℝ) - 1) < α * ((m : ℝ) + 1) := by
          have h2 := mul_lt_mul_of_pos_right hX_lt hm1_pos
          have hL_eq : (1 - α) * (((inc.length : ℝ) - 1) * (1 / ((m : ℝ) + 1))) *
              ((m : ℝ) + 1) = (1 - α) * ((inc.length : ℝ) - 1) := by field_simp
          linarith
        have hmul2 : α * ((m : ℝ) + 1) < (m : ℝ) + 1 := mul_lt_of_lt_one_left hm1_pos hα1
        have hdiv : (inc.length : ℝ) - 1 < ((m : ℝ) + 1) / (1 - α) := by
          rw [lt_div_iff₀ h1α_pos]; linarith
        have hmax : ((m : ℝ) + 1) / (1 - α) ≤
            max ((m : ℝ) * α / (1 - α) ^ 2) (((m : ℝ) + 1) / (1 - α)) := le_max_right _ _
        linarith
      · have hδ_eq : δ = (1 / (m : ℝ)) * (1 - α) := min_eq_right hcase
        rw [hδ_eq] at hX_lt
        have hmul1 : ((inc.length : ℝ) - 1) * (1 - α) ^ 2 < (m : ℝ) * α := by
          have h2 := mul_lt_mul_of_pos_right hX_lt hm_real
          have hL_eq : (1 - α) * (((inc.length : ℝ) - 1) * (1 / (m : ℝ) * (1 - α))) * (m : ℝ) =
              ((inc.length : ℝ) - 1) * (1 - α) ^ 2 := by field_simp
          linarith
        have hdiv : (inc.length : ℝ) - 1 < (m : ℝ) * α / (1 - α) ^ 2 :=
          (lt_div_iff₀ (pow_pos h1α_pos 2)).mpr hmul1
        have hmax : (m : ℝ) * α / (1 - α) ^ 2 ≤
            max ((m : ℝ) * α / (1 - α) ^ 2) (((m : ℝ) + 1) / (1 - α)) := le_max_left _ _
        linarith
    exact Nat.le_floor hL_real_lt.le

private lemma reachableBBState_inv_and_chain {n m : ℕ} (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {s : KnapBBState n m} (hreach : ReachableBBState C w p α s) :
    KnapBBInv C w p s ∧ ∀ u ∈ s.generated, LeftTurnChain C w p α u.inc u.subUB := by
  induction hreach with
  | init =>
    refine ⟨initKnapBBState_inv C w p, fun u hu ↦ ?_⟩
    rw [initKnapBBState_generated, List.mem_singleton] at hu
    subst hu
    rw [mkKnapNode_inc]
    exact LeftTurnChain.nil _
  | @step s hreach hne hgap ih =>
    obtain ⟨hinv_s, hchain_s⟩ := ih
    refine ⟨knapBBStep_preserves_inv hm C w p hinv_s hne hgap hα0 hα1, ?_⟩
    obtain ⟨hq_val, _, _, _, _, hhub_eq, hlb_le, _, _, _, _, _, hq_gen, _⟩ :=
      (knapBBInv_iff C w p s).mp hinv_s
    obtain ⟨v, rest, hpop, hperm, hv_ub⟩ := popBestNode_spec hne
    have hv_mem : v ∈ s.queue := hperm.symm.subset List.mem_cons_self
    have hv_val : ValidKnapNode C w p v := hq_val v hv_mem
    have hv_chain : LeftTurnChain C w p α v.inc v.subUB := hchain_s v (hq_gen v hv_mem)
    have hv_ub_eq : v.ub = s.hub := hv_ub.trans hhub_eq.symm
    have hv_gap : v.lb < α * v.ub := by
      rw [hv_ub_eq]
      exact lt_of_le_of_lt (hlb_le v hv_mem) hgap
    have hv_lb_lt_ub : v.lb < v.ub := by
      have h2 : 0 ≤ v.lb := lb_nonneg_of_validKnapNode C w p hv_val
      have h3 : 0 < α * s.hub := lt_of_le_of_lt (le_trans h2 (hlb_le v hv_mem)) hgap
      have h4 : 0 < s.hub := pos_of_mul_pos_right h3 hα0.le
      rw [hv_ub_eq]
      linarith [mul_lt_of_lt_one_left h4 hα1, hlb_le v hv_mem]
    obtain ⟨jStar, hjStar_br, hjStar_sub, _⟩ :=
      branchItem?_spec_of_lb_lt_ub C w p hv_val hv_lb_lt_ub
    obtain ⟨hch_spec, _⟩ := expandKnapChildren_spec hm C w p hv_val
    intro u hu
    rw [knapBBStep_generated_of_pop C w p hpop, List.mem_append] at hu
    rcases hu with hu_c | hu_g
    · have hc_sub := (hch_spec u hu_c).2
      rw [expandKnapChildren_eq_some C w p hjStar_br] at hu_c
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and, List.mem_singleton] at hu_c
      rcases hu_c with ⟨i, _, rfl⟩ | rfl
      · rw [mkKnapNode_inc]
        exact LeftTurnChain.cons v hv_val rfl hv_chain hv_gap hjStar_br i hc_sub
      · rw [mkKnapNode_inc]
        exact hv_chain.mono hc_sub
    · exact hchain_s u hu_g

/-- Left-turn path bound for $A^{\mathrm{knap}}_\alpha$: for `0 < m` and `0 < α < 1`, every node
in the branching tree of `A^{knap}_α` has at most `knapLeftTurnBound α m` left-turns
(item-to-knapsack inclusions) along its path from the root. -/
theorem knapBB_leftTurns_le {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ) (w p : Fin n → ℕ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {u : KnapNode n m} (hu : IsKnapBBTreeNode C w p α u) :
    u.inc.length ≤ knapLeftTurnBound α m := by
  cases hu with
  | root => simp
  | child hreach hne hgap hpop hc =>
    rename_i s v rest
    obtain ⟨hinv_s, hchain_s⟩ := reachableBBState_inv_and_chain hm C w p hα0 hα1 hreach
    obtain ⟨hq_val, _, _, _, _, hhub_eq, hlb_le, _, _, _, _, _, hq_gen, _⟩ :=
      (knapBBInv_iff C w p s).mp hinv_s
    obtain ⟨v', rest', hpop', hperm', hv_ub'⟩ := popBestNode_spec hne
    rw [hpop] at hpop'
    obtain ⟨rfl, rfl⟩ := Option.some.inj hpop'
    have hv_mem : v ∈ s.queue := hperm'.symm.subset List.mem_cons_self
    have hv_val : ValidKnapNode C w p v := hq_val v hv_mem
    have hv_chain : LeftTurnChain C w p α v.inc v.subUB := hchain_s v (hq_gen v hv_mem)
    have hv_ub_eq : v.ub = s.hub := hv_ub'.trans hhub_eq.symm
    have hv_gap : v.lb < α * v.ub := by
      rw [hv_ub_eq]
      exact lt_of_le_of_lt (hlb_le v hv_mem) hgap
    have hv_lb_lt_ub : v.lb < v.ub := by
      have h2 : 0 ≤ v.lb := lb_nonneg_of_validKnapNode C w p hv_val
      have h3 : 0 < α * s.hub := lt_of_le_of_lt (le_trans h2 (hlb_le v hv_mem)) hgap
      have h4 : 0 < s.hub := pos_of_mul_pos_right h3 hα0.le
      rw [hv_ub_eq]
      linarith [mul_lt_of_lt_one_left h4 hα1, hlb_le v hv_mem]
    obtain ⟨jStar, hjStar_br, _⟩ := branchItem?_spec_of_lb_lt_ub C w p hv_val hv_lb_lt_ub
    obtain ⟨hch_spec, _⟩ := expandKnapChildren_spec hm C w p hv_val
    have hu_sub := (hch_spec u hc).2
    have hu_chain : LeftTurnChain C w p α u.inc u.subUB := by
      rw [expandKnapChildren_eq_some C w p hjStar_br] at hc
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
        decide_eq_true_eq, true_and, List.mem_singleton] at hc
      rcases hc with ⟨i, _, rfl⟩ | rfl
      · rw [mkKnapNode_inc]
        exact LeftTurnChain.cons v hv_val rfl hv_chain hv_gap hjStar_br i hu_sub
      · rw [mkKnapNode_inc]
        exact hv_chain.mono hu_sub
    exact leftTurnChain_length_le hm C w p hα0 hα1 hu_chain

end LeftTurnBound

/-! ### Polynomial Processed-Node Bound and Benchmark Witness -/

section NodeCountBound

private def splitRuns {m : ℕ} : List (Option (Fin m)) → List ℕ × List (Fin m)
  | [] => ([0], [])
  | none :: xs =>
    match splitRuns xs with
    | (r :: rs, is) => ((r + 1) :: rs, is)
    | ([], is) => ([1], is)
  | some i :: xs =>
    let (rs, is) := splitRuns xs
    (0 :: rs, i :: is)

private def unsplitRuns {m : ℕ} : List ℕ → List (Fin m) → List (Option (Fin m))
  | [r], [] => List.replicate r none
  | r :: rs, i :: is => List.replicate r none ++ [some i] ++ unsplitRuns rs is
  | _, _ => []

private lemma splitRuns_length {m : ℕ} (path : List (Option (Fin m))) :
    (splitRuns path).1.length = (splitRuns path).2.length + 1 ∧
    (splitRuns path).1.sum ≤ path.length := by
  induction path with
  | nil => simp [splitRuns]
  | cons x xs ih =>
    rcases x with _ | i
    · rcases h : splitRuns xs with ⟨rs, is⟩
      rw [h] at ih
      cases rs with
      | nil => simp at ih
      | cons r rs' =>
        simp only [splitRuns, h, List.length_cons, List.sum_cons] at ih ⊢
        omega
    · rcases h : splitRuns xs with ⟨rs, is⟩
      rw [h] at ih
      simp only [splitRuns, h, List.length_cons, List.sum_cons, zero_add] at ih ⊢
      omega

private lemma unsplitRuns_splitRuns {m : ℕ} (path : List (Option (Fin m))) :
    unsplitRuns (splitRuns path).1 (splitRuns path).2 = path := by
  induction path with
  | nil => simp [splitRuns, unsplitRuns]
  | cons x xs ih =>
    have hlen := (splitRuns_length xs).1
    rcases x with _ | i
    · rcases h : splitRuns xs with ⟨rs, is⟩
      rw [h] at ih hlen
      cases rs with
      | nil => simp at hlen
      | cons r rs' =>
        simp only [splitRuns, h]
        cases is with
        | nil =>
          have hrs0 : rs' = [] := by
            rw [← List.length_eq_zero_iff]
            simp only [List.length_cons, List.length_nil] at hlen
            omega
          subst hrs0
          simp only [unsplitRuns, List.replicate_succ] at ih ⊢
          rw [ih]
        | cons i' is' =>
          cases rs' with
          | nil => simp at hlen
          | cons r' rs'' =>
            simp only [unsplitRuns, List.replicate_succ, List.cons_append] at ih ⊢
            rw [ih]
    · rcases h : splitRuns xs with ⟨rs, is⟩
      rw [h] at ih hlen
      cases rs with
      | nil => simp at hlen
      | cons r rs' =>
        simp only [splitRuns, h, unsplitRuns, List.replicate_zero, List.nil_append,
          List.singleton_append]
        rw [ih]

private lemma splitRuns_snd_length {m : ℕ} (path : List (Option (Fin m))) :
    (splitRuns path).2.length = (path.filter Option.isSome).length := by
  induction path with
  | nil => simp [splitRuns]
  | cons x xs ih =>
    rcases x with _ | i
    · rcases h : splitRuns xs with ⟨rs, is⟩
      rw [h] at ih
      cases rs <;> simp [splitRuns, h, ih]
    · simp [splitRuns, ih]

private lemma runKnapBBLoop_reachable {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ) (α : ℝ)
    {s : KnapBBState n m} (hreach : ReachableBBState C w p α s) :
    ReachableBBState C w p α (runKnapBBLoop C w p α s) := by
  suffices h : ∀ wt : ℕ, ∀ s : KnapBBState n m, knapQueueWeight m n s.queue = wt →
      ReachableBBState C w p α s → ReachableBBState C w p α (runKnapBBLoop C w p α s) from
    h (knapQueueWeight m n s.queue) s rfl hreach
  intro wt
  induction wt using Nat.strong_induction_on with
  | ind wt ih =>
    intro s hwt hr
    by_cases hrun : (∀ u ∈ s.queue, ValidKnapNode C w p u) ∧
        (s.queue ≠ [] ∧ s.hlb < α * s.hub)
    · rw [runKnapBBLoop_step_of_continue C w p α hrun.1 hrun.2.1 hrun.2.2]
      have hlt := knapQueueWeight_step_lt C w p s hrun.2.1 hrun.1
      rw [hwt] at hlt
      exact ih _ hlt (knapBBStep C w p s) rfl (ReachableBBState.step hr hrun.2.1 hrun.2.2)
    · rw [runKnapBBLoop_stop_of_not C w p α hrun]
      exact hr

private lemma reachableBBState_generated_tree {n m : ℕ} (C : Fin m → ℕ) (w p : Fin n → ℕ)
    (α : ℝ) {s : KnapBBState n m} (hreach : ReachableBBState C w p α s) :
    ∀ u ∈ s.generated, IsKnapBBTreeNode C w p α u := by
  induction hreach with
  | init =>
    intro u hu
    rw [initKnapBBState_generated, List.mem_singleton] at hu
    subst hu
    exact IsKnapBBTreeNode.root
  | @step s hreach hne hgap ih =>
    obtain ⟨v, rest, hpop, _⟩ := popBestNode_spec hne
    intro u hu
    rw [knapBBStep_generated_of_pop C w p hpop, List.mem_append] at hu
    rcases hu with hu_c | hu_g
    · exact IsKnapBBTreeNode.child hreach hne hgap hpop hu_c
    · exact ih u hu_g

/-- Polynomial processed-node bound for $A^{\mathrm{knap}}_\alpha$: for `0 < m` and `0 < α < 1`,
`knapBB C w p α` processes at most `(c + 1) * (n + 1) ^ (c + 1) * m ^ c` nodes in the branching
tree, where `c = knapLeftTurnBound α m`. -/
theorem knapBB_processedNodes_le {n m : ℕ} (hm : 0 < m) (C : Fin m → ℕ)
    (w p : Fin n → ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let c := knapLeftTurnBound α m
    (knapBB C w p α).processedNodes ≤ (c + 1) * (n + 1) ^ (c + 1) * m ^ c := by
  classical
  intro c
  have hreach_f : ReachableBBState C w p α (runKnapBBLoop C w p α (initKnapBBState C w p)) :=
    runKnapBBLoop_reachable C w p α ReachableBBState.init
  obtain ⟨hinv_f, _⟩ := runKnapBBLoop_inv hm C w p hα0 hα1 (initKnapBBState C w p)
    (initKnapBBState_inv C w p)
  set final := runKnapBBLoop C w p α (initKnapBBState C w p)
  obtain ⟨_, _, _, _, _, _, _, _, _, hproc_le, _, hgen_nodup, _, _, _, _, hgen_path⟩ :=
    (knapBBInv_iff C w p final).mp hinv_f
  have hgen_tree := reachableBBState_generated_tree C w p α hreach_f
  let IndexTuple := Σ l : Fin (c + 1), (Fin (l.1 + 1) → Fin (n + 1)) × (Fin l.1 → Fin m)
  let root := mkKnapNode C w p [] ∅
  have hroot_val := root_validKnapNode C w p
  let decode : IndexTuple → Option (KnapNode n m) := fun ⟨l, rFun, iFun⟩ ↦
    nodeOfPathFwd C w p root
      (unsplitRuns ((List.finRange (l.1 + 1)).map (fun k ↦ (rFun k).1))
        ((List.finRange l.1).map iFun))
  have hex_decode : ∀ u ∈ final.generated, ∃ t : IndexTuple, decode t = some u := by
    intro u hu
    obtain ⟨path, hpath⟩ := hgen_path u hu
    have hu_tree := hgen_tree u hu
    have hleft_le : u.inc.length ≤ c := knapBB_leftTurns_le hm C w p hα0 hα1 hu_tree
    have hlt_eq := nodeOfPathFwd_leftTurns C w p root hroot_val path hpath
    have hroot_inc : root.inc.length = 0 := by simp [root]
    have hsnd_eq : (splitRuns path).2.length = u.inc.length := by
      rw [splitRuns_snd_length]; omega
    have hspec := nodeOfPathFwd_spec C w p root hroot_val path hpath
    have hroot_dc : decidedCount root = 0 := by simp [root, decidedCount_def]
    have hpath_le_n : path.length ≤ n := by
      have hdc_le : decidedCount u ≤ n := by
        simpa [decidedCount_def] using Finset.card_le_univ (fixedItems u.inc ∪ u.exc)
      omega
    have hlen_sr := splitRuns_length path
    let l : Fin (c + 1) := ⟨(splitRuns path).2.length, Nat.lt_succ_of_le (hsnd_eq ▸ hleft_le)⟩
    let rFun : Fin (l.1 + 1) → Fin (n + 1) := fun k ↦
      ⟨(splitRuns path).1[k.1], by
        have hk1 : k.1 < (splitRuns path).1.length := by rw [hlen_sr.1]; exact k.isLt
        have hmem := List.le_sum_of_mem (List.getElem_mem hk1)
        omega⟩
    let iFun : Fin l.1 → Fin m := fun k ↦ (splitRuns path).2[k.1]
    refine ⟨⟨l, rFun, iFun⟩, ?_⟩
    have hrs_eq : (List.finRange (l.1 + 1)).map (fun k ↦ (rFun k).1) = (splitRuns path).1 := by
      refine List.ext_getElem (by simp [l, hlen_sr.1]) fun k hk1 hk2 ↦ ?_
      simp [rFun]
    have his_eq : (List.finRange l.1).map iFun = (splitRuns path).2 := by
      refine List.ext_getElem (by simp; rfl) fun k hk1 hk2 ↦ ?_
      simp [iFun]
    dsimp only [decode]
    rw [hrs_eq, his_eq, unsplitRuns_splitRuns, hpath]
  let enc : KnapNode n m → IndexTuple := fun u ↦
    if hu : u ∈ final.generated then (hex_decode u hu).choose
    else ⟨⟨0, Nat.zero_lt_succ c⟩, (fun _ ↦ ⟨0, Nat.zero_lt_succ n⟩), Fin.elim0⟩
  have hinj : Set.InjOn enc (final.generated.toFinset : Set (KnapNode n m)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁' : u₁ ∈ final.generated := List.mem_toFinset.mp hu₁
    have hu₂' : u₂ ∈ final.generated := List.mem_toFinset.mp hu₂
    have h1 : decode (enc u₁) = some u₁ := by
      dsimp only [enc]; split_ifs; exact (hex_decode u₁ hu₁').choose_spec
    have h2 : decode (enc u₂) = some u₂ := by
      dsimp only [enc]; split_ifs; exact (hex_decode u₂ hu₂').choose_spec
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hcard_le : final.generated.length ≤ Fintype.card IndexTuple := by
    rw [← List.toFinset_card_of_nodup hgen_nodup]
    simpa using Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  have hcard_tuple : Fintype.card IndexTuple ≤ (c + 1) * (n + 1) ^ (c + 1) * m ^ c := by
    have h1 : Fintype.card IndexTuple =
        ∑ l : Fin (c + 1), (n + 1) ^ (l.1 + 1) * m ^ l.1 := by
      simp [IndexTuple, Fintype.card_sigma, Fintype.card_prod]
    have h2 : ∑ l : Fin (c + 1), (n + 1) ^ (l.1 + 1) * m ^ l.1 ≤
        ∑ _l : Fin (c + 1), (n + 1) ^ (c + 1) * m ^ c := by
      refine Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul ?_ ?_
      · exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_le_succ (Nat.lt_succ_iff.mp l.isLt))
      · exact Nat.pow_le_pow_right hm (Nat.lt_succ_iff.mp l.isLt)
    have h3 : (∑ _l : Fin (c + 1), (n + 1) ^ (c + 1) * m ^ c) =
        (c + 1) * (n + 1) ^ (c + 1) * m ^ c := by
      simp [mul_assoc]
    omega
  rw [knapBB_processedNodes_eq]
  exact le_trans hproc_le (le_trans hcard_le hcard_tuple)

/-- Polynomial processed-node bound for $A^{\mathrm{knap}}_\alpha$ when `1 ≤ n`:
`(knapBB C w p α).processedNodes ≤ (c + 1) * 2 ^ (c + 1) * n ^ (c + 1) * m ^ c` where
`c = knapLeftTurnBound α m`. -/
theorem knapBB_processedNodes_le_of_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m)
    (C : Fin m → ℕ) (w p : Fin n → ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let c := knapLeftTurnBound α m
    (knapBB C w p α).processedNodes ≤ (c + 1) * 2 ^ (c + 1) * n ^ (c + 1) * m ^ c := by
  intro c
  have hbase := knapBB_processedNodes_le hm C w p hα0 hα1
  have hn1 : n + 1 ≤ 2 * n := by omega
  have hpow : (n + 1) ^ (c + 1) ≤ 2 ^ (c + 1) * n ^ (c + 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hn1 (c + 1)
  calc (knapBB C w p α).processedNodes
      ≤ (c + 1) * (n + 1) ^ (c + 1) * m ^ c := hbase
    _ ≤ (c + 1) * (2 ^ (c + 1) * n ^ (c + 1)) * m ^ c := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
    _ = (c + 1) * 2 ^ (c + 1) * n ^ (c + 1) * m ^ c := by ring

/-! ### Benchmark Witness -/

/-- Benchmark 2-knapsack capacity vector `C = ![5, 4]`. -/
def benchmarkKnapC : Fin 2 → ℕ
  | 0 => 5
  | 1 => 4

/-- Benchmark 4-item weight vector `w = ![3, 3, 2, 4]`. -/
def benchmarkKnapW : Fin 4 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 2
  | 3 => 4

/-- Benchmark 4-item profit vector `p = ![6, 5, 3, 4]`. -/
def benchmarkKnapP : Fin 4 → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 3
  | 3 => 4

/-- Non-degenerate 4-item, 2-knapsack witness instantiating `knapBB` at `α = 3 / 4` and verifying
integer feasibility, `(3 / 4)`-approximation, root left-turn depth bound, and polynomial
node-count bound. -/
theorem benchmark_knapBB_witness :
    let α : ℝ := 3 / 4
    let res := knapBB benchmarkKnapC benchmarkKnapW benchmarkKnapP α
    let c := knapLeftTurnBound α 2
    IsIntKnapsackSol benchmarkKnapC benchmarkKnapW res.sol ∧
    knapsackProfit benchmarkKnapP res.sol ≥
      α * knapsackOptProfit benchmarkKnapC benchmarkKnapW benchmarkKnapP ∧
    IsKnapBBTreeNode benchmarkKnapC benchmarkKnapW benchmarkKnapP α
      (mkKnapNode benchmarkKnapC benchmarkKnapW benchmarkKnapP [] ∅) ∧
    (mkKnapNode benchmarkKnapC benchmarkKnapW benchmarkKnapP [] ∅).inc.length ≤ c ∧
    res.processedNodes ≤ (c + 1) * 2 ^ (c + 1) * 4 ^ (c + 1) * 2 ^ c := by
  refine ⟨knapBB_isIntKnapsackSol (by omega) benchmarkKnapC benchmarkKnapW benchmarkKnapP (3 / 4),
    knapBB_approx (by omega) benchmarkKnapC benchmarkKnapW benchmarkKnapP
      (by norm_num) (by norm_num),
    IsKnapBBTreeNode.root,
    knapBB_leftTurns_le (by omega) benchmarkKnapC benchmarkKnapW benchmarkKnapP
      (by norm_num) (by norm_num) IsKnapBBTreeNode.root,
    knapBB_processedNodes_le_of_pos (by omega) (by omega) benchmarkKnapC benchmarkKnapW
      benchmarkKnapP (by norm_num) (by norm_num)⟩

end NodeCountBound

end Papers.arxiv_2504_15885
