module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Papers.arxiv_2510_12952.CLUM
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Boolean Combinatorial Betting Markets over CNF Formulas (Section 2.2)

This module formalizes the combinatorial Boolean betting market model and its parsimonious
2-CNF normalization from Section 2.2 (`main.tex:357-441`) of Papireddygari, Wang, Waggoner,
and Pennock, *"Efficiency of Constant Log Utility Market Makers"* (`arXiv:2510.12952`):

* Distinct-variable 2-clauses (`IsTwoClauseDistinct`) and CNF share vectors (`cnfShareVec`).
* **Lemma `lemma:notallC`** (`main.tex:439-441`): `clumCost_sub_mul_lt` and
  `clumCost_sub_mul_lt_of_twoClauseDistinct`.
* **Proposition `prop:solutions`** (`main.tex:402-404`, `423-437`): `clumPrice_inv_gap`,
  `modelCount_eq_floor_inv_clumPrice_of_le`, and `modelCount_eq_floor_inv_clumPrice`.
* Parsimonious normalization `toBooleanMarketCNF` sending an arbitrary `2-CNF` formula `ψ` to a
  distinct-variable `2-CNF` with `k < 2 ^ n` and identical `modelCount`.
-/

public section

namespace Papers.arxiv_2510_12952

open Cslib.Logic.PL Finset

section BooleanMarket

/-- A 2-clause security on two distinct Boolean variables (`main.tex:367`). -/
def IsTwoClauseDistinct (c : Clause ℕ) : Prop :=
  ∃ l₁ l₂ : Literal ℕ, c = [l₁, l₂] ∧ l₁.1 ≠ l₂.1

/-- Unfolding characterization of `IsTwoClauseDistinct`. -/
theorem IsTwoClauseDistinct_iff (c : Clause ℕ) :
    IsTwoClauseDistinct c ↔ ∃ l₁ l₂ : Literal ℕ, c = [l₁, l₂] ∧ l₁.1 ≠ l₂.1 :=
  Iff.rfl

/-- Share vector `q_τ = q * |{i : τ ⊨ c_i}|` after purchasing `q` shares of each clause security
in `φ` (`main.tex:369`, `407`, `413`). -/
def cnfShareVec (φ : CNF ℕ) (q : ℝ) (τ : φ.vars.toFinset → Bool) : ℝ :=
  (φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) : ℝ) * q

/-- Every distinct-variable 2-clause has a falsifying assignment on its occurring variables. -/
theorem exists_unsat_of_twoClauseDistinct {φ : CNF ℕ} (hne : φ ≠ [])
    (h2 : ∀ c ∈ φ, IsTwoClauseDistinct c) :
    ∃ τ : φ.vars.toFinset → Bool, φ.eval (φ.extendAssignment τ) = false := by
  classical
  cases φ with
  | nil => exact absurd rfl hne
  | cons c cs =>
    obtain ⟨l₁, l₂, rfl, hne12⟩ := h2 c (List.mem_cons_self ..)
    let σ : ℕ → Bool := fun v ↦ if v = l₁.1 then !l₁.2 else if v = l₂.1 then !l₂.2 else false
    refine ⟨fun v ↦ σ v.1, ?_⟩
    rw [CNF.eval_extendAssignment_restrict]
    have hc_false : Clause.eval σ [l₁, l₂] = false := by
      cases h1 : l₁.2 <;> cases h2 : l₂.2 <;>
        simp [Clause.eval, Literal.eval, σ, hne12.symm, h1, h2]
    simp [CNF.eval, hc_false]

/-- For `0 ≤ q`, no outcome receives more than `φ.length * q` shares. -/
theorem cnfShareVec_le (φ : CNF ℕ) {q : ℝ} (hq : 0 ≤ q) (τ : φ.vars.toFinset → Bool) :
    cnfShareVec φ q τ ≤ (φ.length : ℝ) * q := by
  unfold cnfShareVec
  have hle : (φ.countP fun c ↦ c.eval (φ.extendAssignment τ) : ℝ) ≤ (φ.length : ℝ) :=
    Nat.cast_le.mpr (List.countP_le_length)
  exact mul_le_mul_of_nonneg_right hle hq

/-- A satisfying assignment `τ` of `φ` satisfies every clause and therefore holds `φ.length * q`
shares (`main.tex:412-413`). -/
theorem cnfShareVec_eq_of_sat {φ : CNF ℕ} (q : ℝ) {τ : φ.vars.toFinset → Bool}
    (hsat : φ.eval (φ.extendAssignment τ) = true) :
    cnfShareVec φ q τ = (φ.length : ℝ) * q := by
  unfold cnfShareVec
  have hall : ∀ c ∈ φ, c.eval (φ.extendAssignment τ) = true := by
    simpa [CNF.eval, List.all_eq_true] using hsat
  rw [List.countP_eq_length.mpr hall]

/-- A falsifying assignment `τ` of `φ` fails at least one clause, so for `0 ≤ q` its share count
is at most `(φ.length - 1) * q` (`main.tex:437`). -/
theorem cnfShareVec_le_pred_of_unsat {φ : CNF ℕ} {q : ℝ} (hq : 0 ≤ q)
    {τ : φ.vars.toFinset → Bool} (hunsat : φ.eval (φ.extendAssignment τ) = false) :
    cnfShareVec φ q τ ≤ ((φ.length : ℝ) - 1) * q := by
  unfold cnfShareVec
  have hex : ∃ c ∈ φ, c.eval (φ.extendAssignment τ) = false := by
    have hnot : ¬ (∀ c ∈ φ, c.eval (φ.extendAssignment τ) = true) := by
      intro hall
      have ht : φ.eval (φ.extendAssignment τ) = true := by
        simpa [CNF.eval, List.all_eq_true] using hall
      exact Bool.false_ne_true (hunsat.symm.trans ht)
    push Not at hnot
    obtain ⟨c, hc, hne⟩ := hnot
    exact ⟨c, hc, Bool.eq_false_iff.mpr hne⟩
  have hlt : φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) < φ.length := by
    by_contra hge
    push Not at hge
    have heq := le_antisymm List.countP_le_length hge
    obtain ⟨c, hc, hcf⟩ := hex
    have := List.countP_eq_length.mp heq c hc
    exact Bool.false_ne_true (hcf.symm.trans this)
  have hleNat : φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) + 1 ≤ φ.length := hlt
  have hleR : (φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) : ℝ) ≤ (φ.length : ℝ) - 1 := by
    have : (φ.countP (fun c ↦ c.eval (φ.extendAssignment τ)) : ℝ) + 1 ≤ (φ.length : ℝ) := by
      exact_mod_cast hleNat
    linarith
  exact mul_le_mul_of_nonneg_right hleR hq

/-- **Lemma `lemma:notallC`** (`main.tex:439-441`):
If `0 < C₀`, `0 < q`, and at least one outcome falsifies `φ`, then `C'(q) - k * q < C₀`. -/
theorem clumCost_sub_mul_lt {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q) (φ : CNF ℕ)
    (hunsat : ∃ τ : φ.vars.toFinset → Bool, φ.eval (φ.extendAssignment τ) = false) :
    clumCost C₀ (cnfShareVec φ q) - (φ.length : ℝ) * q < C₀ := by
  by_contra hge
  push Not at hge
  set C := clumCost C₀ (cnfShareVec φ q)
  have hC_ge : ∀ τ, C₀ ≤ C - cnfShareVec φ q τ := fun τ ↦ by
    have := cnfShareVec_le φ (le_of_lt hq) τ
    linarith
  obtain ⟨τ₀, hτ₀⟩ := hunsat
  have hC_gt : C₀ < C - cnfShareVec φ q τ₀ := by
    have := cnfShareVec_le_pred_of_unsat (le_of_lt hq) hτ₀
    linarith
  have hN : (0 : ℝ) < Fintype.card (φ.vars.toFinset → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_gt : ∑ _τ : φ.vars.toFinset → Bool, Real.log C₀ <
      ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ) := by
    refine Finset.sum_lt_sum (fun τ _ ↦ Real.log_le_log hC₀ (hC_ge τ))
      ⟨τ₀, Finset.mem_univ τ₀, Real.log_lt_log hC₀ hC_gt⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_gt
  have hU := clumUtility_clumCost hC₀ (cnfShareVec φ q)
  rw [clumUtility_eq] at hU
  have hsum_eq : ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ) =
      (Fintype.card (φ.vars.toFinset → Bool) : ℝ) * Real.log C₀ := by
    have hN_ne : (Fintype.card (φ.vars.toFinset → Bool) : ℝ) ≠ 0 := ne_of_gt hN
    calc ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ)
        = (Fintype.card (φ.vars.toFinset → Bool) : ℝ) *
            ((Fintype.card (φ.vars.toFinset → Bool) : ℝ)⁻¹ *
              ∑ τ : φ.vars.toFinset → Bool, Real.log (C - cnfShareVec φ q τ)) := by
          rw [mul_inv_cancel_left₀ hN_ne]
      _ = (Fintype.card (φ.vars.toFinset → Bool) : ℝ) * Real.log C₀ := by
          rw [hU]
  linarith

/-- **Lemma `lemma:notallC`** specialized to a nonempty list of distinct-variable 2-clauses
(`main.tex:367`, `439-441`). -/
theorem clumCost_sub_mul_lt_of_twoClauseDistinct {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 < q)
    {φ : CNF ℕ} (hne : φ ≠ []) (h2 : ∀ c ∈ φ, IsTwoClauseDistinct c) :
    clumCost C₀ (cnfShareVec φ q) - (φ.length : ℝ) * q < C₀ :=
  clumCost_sub_mul_lt hC₀ hq φ (exists_unsat_of_twoClauseDistinct hne h2)

/-- **Gap property for Proposition `prop:solutions`** (`main.tex:402-404`, `423-437`):
for any `q ≥ C₀ * (2 ^ φ.numVars - 1)` and any satisfying assignment `ω` of `φ`,
`p_ω = clumPrice C₀ (cnfShareVec φ q) ω` satisfies `0 < p_ω ≤ 1` and
`|M| ≤ 1 / p_ω < |M| + 1 - 2 ^ (-φ.numVars)` (or `|M| = 1 / p_ω = 2 ^ φ.numVars`). -/
theorem clumPrice_inv_gap {C₀ q : ℝ} (hC₀ : 0 < C₀) (φ : CNF ℕ)
    (hq : C₀ * ((2 : ℝ) ^ φ.numVars - 1) ≤ q)
    {ω : φ.vars.toFinset → Bool} (hω : φ.eval (φ.extendAssignment ω) = true) :
    let p := clumPrice C₀ (cnfShareVec φ q) ω
    0 < p ∧ p ≤ 1 ∧ (φ.modelCount : ℝ) ≤ p⁻¹ ∧
      (((φ.modelCount : ℝ) = (2 : ℝ) ^ φ.numVars ∧ p⁻¹ = (2 : ℝ) ^ φ.numVars) ∨
        (φ.modelCount + 1 ≤ 2 ^ φ.numVars ∧
          p⁻¹ < (φ.modelCount : ℝ) + 1 - ((2 : ℝ) ^ φ.numVars)⁻¹)) := by
  classical
  set n : ℕ := φ.numVars
  have h2n_ge_one : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hq_nonneg : 0 ≤ q := (mul_nonneg (le_of_lt hC₀) (sub_nonneg.mpr h2n_ge_one)).trans hq
  set C : ℝ := clumCost C₀ (cnfShareVec φ q)
  set M : Finset (φ.vars.toFinset → Bool) :=
    Finset.univ.filter fun τ ↦ φ.eval (φ.extendAssignment τ) = true
  have hM_card : M.card = φ.modelCount := rfl
  have hcard_univ : Fintype.card (φ.vars.toFinset → Bool) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, n, CNF.numVars]
  have hqω : cnfShareVec φ q ω = (φ.length : ℝ) * q := cnfShareVec_eq_of_sat q hω
  have hinv : (clumPrice C₀ (cnfShareVec φ q) ω)⁻¹ =
      (M.card : ℝ) + ∑ τ ∈ Mᶜ, (C - (φ.length : ℝ) * q) / (C - cnfShareVec φ q τ) := by
    rw [inv_clumPrice_eq C₀ (cnfShareVec φ q) ω]
    have hsplit := (Finset.sum_add_sum_compl M
      (fun τ ↦ (C - cnfShareVec φ q ω) / (C - cnfShareVec φ q τ))).symm
    rw [hsplit]
    congr 1
    · calc ∑ τ ∈ M, (C - cnfShareVec φ q ω) / (C - cnfShareVec φ q τ)
          = ∑ _τ ∈ M, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            have hτ_sat : φ.eval (φ.extendAssignment τ) = true := (Finset.mem_filter.mp hτ).2
            rw [hqω, cnfShareVec_eq_of_sat q hτ_sat,
              div_self (ne_of_gt (by rw [← hqω]; exact clumCost_sub_pos hC₀ _ ω))]
        _ = (M.card : ℝ) := by simp
    · refine Finset.sum_congr rfl fun τ _ ↦ by rw [hqω]
  set rem : ℝ := ∑ τ ∈ Mᶜ, (C - (φ.length : ℝ) * q) / (C - cnfShareVec φ q τ)
  have hrem_nonneg : 0 ≤ rem := by
    refine Finset.sum_nonneg fun τ _ ↦ div_nonneg ?_ ?_
    · rw [← hqω]; exact le_of_lt (clumCost_sub_pos hC₀ _ ω)
    · exact le_of_lt (clumCost_sub_pos hC₀ _ τ)
  have hp_pos : 0 < clumPrice C₀ (cnfShareVec φ q) ω := clumPrice_pos hC₀ _ ω
  have hp_le_one : clumPrice C₀ (cnfShareVec φ q) ω ≤ 1 := clumPrice_le_one hC₀ _ ω
  refine ⟨hp_pos, hp_le_one, by rw [hinv, ← hM_card]; linarith, ?_⟩
  by_cases hMc : Mᶜ = ∅
  · left
    have hM_univ : M = Finset.univ := by
      ext τ
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : τ ∈ Mᶜ := Finset.mem_compl.mpr hnot
      rw [hMc] at this
      exact Finset.notMem_empty τ this
    have hM2n : M.card = 2 ^ n := by rw [hM_univ, Finset.card_univ, hcard_univ]
    have hrem0 : rem = 0 := by simp [rem, hMc]
    rw [← hM_card]
    refine ⟨?_, ?_⟩
    · rw [hM2n]; push_cast; rfl
    · rw [hinv, hrem0, add_zero, hM2n]; push_cast; rfl
  · right
    obtain ⟨τ₀, hτ₀_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hMc
    have hτ₀_unsat : φ.eval (φ.extendAssignment τ₀) = false := by
      have hnot : τ₀ ∉ M := Finset.mem_compl.mp hτ₀_mem
      have hne : φ.eval (φ.extendAssignment τ₀) ≠ true := by
        simpa [M, Finset.mem_filter] using hnot
      exact Bool.eq_false_iff.mpr hne
    have hn_pos : 0 < n := by
      by_contra hn0
      push Not at hn0
      have hcard1 : Fintype.card (φ.vars.toFinset → Bool) = 1 := by
        rw [hcard_univ, Nat.le_zero.mp hn0]; simp
      have : Subsingleton (φ.vars.toFinset → Bool) :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      have heq : τ₀ = ω := Subsingleton.elim τ₀ ω
      rw [heq] at hτ₀_unsat
      exact Bool.false_ne_true (hτ₀_unsat.symm.trans hω)
    have h2n_gt_one : (1 : ℝ) < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hn_pos)
    have hq_pos : 0 < q := lt_of_lt_of_le (mul_pos hC₀ (sub_pos.mpr h2n_gt_one)) hq
    have hdiff_pos : 0 < C - (φ.length : ℝ) * q := by
      rw [← hqω]; exact clumCost_sub_pos hC₀ _ ω
    have hdiff_lt_C₀ : C - (φ.length : ℝ) * q < C₀ :=
      clumCost_sub_mul_lt hC₀ hq_pos φ ⟨τ₀, hτ₀_unsat⟩
    have hterm_le : ∀ τ ∈ Mᶜ,
        (C - (φ.length : ℝ) * q) / (C - cnfShareVec φ q τ) ≤
          (C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q) := by
      intro τ hτ
      have hτ_unsat : φ.eval (φ.extendAssignment τ) = false := by
        have hnot : τ ∉ M := Finset.mem_compl.mp hτ
        exact Bool.eq_false_iff.mpr (by simpa [M, Finset.mem_filter] using hnot)
      have hqτ := cnfShareVec_le_pred_of_unsat (le_of_lt hq_pos) hτ_unsat
      have hdenom_ge : C - (φ.length : ℝ) * q + q ≤ C - cnfShareVec φ q τ := by linarith
      exact div_le_div_of_nonneg_left (le_of_lt hdiff_pos) (by linarith) hdenom_ge
    have hMc_pos_nat : 0 < Mᶜ.card := (Finset.nonempty_iff_ne_empty.mpr hMc).card_pos
    have hM_plus : φ.modelCount + 1 ≤ 2 ^ n := by
      rw [← hM_card, ← hcard_univ]
      have hsum := Finset.card_add_card_compl M
      omega
    have hcard_le : (Mᶜ.card : ℝ) ≤ (2 : ℝ) ^ n - 1 := by
      have h1 : M.card + Mᶜ.card = 2 ^ n := by
        rw [← hcard_univ]; exact Finset.card_add_card_compl M
      have hM_ge : 1 ≤ M.card :=
        Finset.card_pos.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩
      have hle : Mᶜ.card ≤ 2 ^ n - 1 := by omega
      have h2n_one : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_two_pow
      calc (Mᶜ.card : ℝ) ≤ ((2 ^ n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
        _ = (2 : ℝ) ^ n - 1 := by rw [Nat.cast_sub h2n_one]; push_cast; rfl
    have hfrac_lt : (C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q) < ((2 : ℝ) ^ n)⁻¹ := by
      have hdenom_pos : 0 < C - (φ.length : ℝ) * q + q := by linarith
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [div_lt_iff₀ hdenom_pos, inv_mul_eq_div, lt_div_iff₀ h2n_pos]
      nlinarith
    have hMc_pos : (0 : ℝ) < Mᶜ.card := Nat.cast_pos.mpr hMc_pos_nat
    have hrem_lt : rem < 1 - ((2 : ℝ) ^ n)⁻¹ := by
      calc rem ≤ ∑ _τ ∈ Mᶜ, (C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q) :=
            Finset.sum_le_sum hterm_le
        _ = (Mᶜ.card : ℝ) * ((C - (φ.length : ℝ) * q) / (C - (φ.length : ℝ) * q + q)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Mᶜ.card : ℝ) * ((2 : ℝ) ^ n)⁻¹ := mul_lt_mul_of_pos_left hfrac_lt hMc_pos
        _ ≤ ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 1 - ((2 : ℝ) ^ n)⁻¹ := by
            rw [sub_mul, mul_inv_cancel₀ (by positivity), one_mul]
    refine ⟨hM_plus, ?_⟩
    rw [hinv, ← hM_card]
    linarith

/-- **Proposition `prop:solutions`** generalized (`main.tex:402-404`, `423-437`):
for any `q ≥ C₀ * (2 ^ φ.numVars - 1)` and any satisfying assignment `ω` of `φ`,
`φ.modelCount = ⌊1 / p_ω⌋`. -/
theorem modelCount_eq_floor_inv_clumPrice_of_le {C₀ q : ℝ} (hC₀ : 0 < C₀) (φ : CNF ℕ)
    (hq : C₀ * ((2 : ℝ) ^ φ.numVars - 1) ≤ q)
    {ω : φ.vars.toFinset → Bool} (hω : φ.eval (φ.extendAssignment ω) = true) :
    φ.modelCount = Nat.floor (clumPrice C₀ (cnfShareVec φ q) ω)⁻¹ := by
  obtain ⟨hp_pos, _, hM_le, hgap⟩ := clumPrice_inv_gap hC₀ φ hq hω
  have hlt1 : (clumPrice C₀ (cnfShareVec φ q) ω)⁻¹ < (φ.modelCount : ℝ) + 1 := by
    rcases hgap with ⟨hM2, hp2⟩ | ⟨_, hp_lt⟩
    · linarith
    · have : (0 : ℝ) < ((2 : ℝ) ^ φ.numVars)⁻¹ := by positivity
      linarith
  symm
  rw [Nat.floor_eq_iff (inv_nonneg.mpr (le_of_lt hp_pos))]
  exact ⟨hM_le, hlt1⟩

/-- **Proposition `prop:solutions`** (`main.tex:402-404`, `423-437`):
Setting `q = C₀ * (2 ^ φ.numVars - 1)`, for any satisfying assignment `ω` of `φ`, the number of
satisfying assignments `φ.modelCount` equals `⌊1 / p_ω⌋`. -/
theorem modelCount_eq_floor_inv_clumPrice {C₀ : ℝ} (hC₀ : 0 < C₀) (φ : CNF ℕ)
    {ω : φ.vars.toFinset → Bool} (hω : φ.eval (φ.extendAssignment ω) = true) :
    φ.modelCount =
      Nat.floor (clumPrice C₀ (cnfShareVec φ (C₀ * ((2 : ℝ) ^ φ.numVars - 1))) ω)⁻¹ :=
  modelCount_eq_floor_inv_clumPrice_of_le hC₀ φ le_rfl hω

end BooleanMarket

section Normalization

/-- Pin variables `0` and `1` to `true` using three distinct-variable 2-clauses. -/
def pin01CNF : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)]]

/-- Pad with `L + 2` fresh odd variables `2 * (i + 1) + 1`, each pinned to `true` against `0`. -/
def padClauses (L : ℕ) : CNF ℕ :=
  (List.range (L + 2)).map fun i ↦ [(2 * (i + 1) + 1, true), (0, false)]

/-- Definitional characterization of `padClauses`. -/
theorem padClauses_eq (L : ℕ) :
    padClauses L = (List.range (L + 2)).map fun i ↦ [(2 * (i + 1) + 1, true), (0, false)] := by
  unfold padClauses; rfl

/-- Convert any width-`≤ 2` clause on variables `≥ 2` into an equivalent distinct-variable
2-clause (assuming `0` and `1` are pinned to `true`). -/
def fixTwoClause : Clause ℕ → Clause ℕ
  | [l₁, l₂] =>
    if l₁.1 = l₂.1 then
      if l₁.2 = l₂.2 then [l₁, (0, false)] else [l₁, (0, true)]
    else [l₁, l₂]
  | [l₁] => [l₁, (0, false)]
  | _ => [(0, false), (1, false)]

/-- Explicit conditional characterization of `fixTwoClause` via `List.length` and `List.getD`. -/
theorem fixTwoClause_eq (c : Clause ℕ) :
    fixTwoClause c =
      if (c.length == 2) = true then
        if decide ((c.getD 0 (0, false)).1 = (c.getD 1 (0, false)).1) = true then
          if decide ((c.getD 0 (0, false)).2 = (c.getD 1 (0, false)).2) = true then
            [c.getD 0 (0, false), (0, false)]
          else [c.getD 0 (0, false), (0, true)]
        else [c.getD 0 (0, false), c.getD 1 (0, false)]
      else if (c.length == 1) = true then [c.getD 0 (0, false), (0, false)]
      else [(0, false), (1, false)] := by
  rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | ⟨l₃, rest⟩⟩⟩ <;> simp [fixTwoClause]

/-- Parsimonious polytime normalization of any `2-CNF` formula `ψ` into a Boolean betting market
formula (`main.tex:367-369`): every clause satisfies `IsTwoClauseDistinct`, `k < 2 ^ n`, and
`modelCount` is preserved. -/
def toBooleanMarketCNF (ψ : CNF ℕ) : CNF ℕ :=
  pin01CNF ++ (ψ.relabel (fun v ↦ 2 * v + 2)).map fixTwoClause ++ padClauses ψ.length

/-- Definitional characterization of `toBooleanMarketCNF`. -/
theorem toBooleanMarketCNF_eq (ψ : CNF ℕ) :
    toBooleanMarketCNF ψ =
      pin01CNF ++ (ψ.relabel (fun v ↦ 2 * v + 2)).map fixTwoClause ++ padClauses ψ.length := by
  unfold toBooleanMarketCNF; rfl

theorem toBooleanMarketCNF_twoClauseDistinct (ψ : CNF ℕ) :
    ∀ c ∈ toBooleanMarketCNF ψ, IsTwoClauseDistinct c := by
  intro c hc
  simp only [toBooleanMarketCNF, List.mem_append, List.mem_map] at hc
  rcases hc with (hc | ⟨c₀, hc₀, rfl⟩) | hc
  · simp only [pin01CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide⟩
  · obtain ⟨c₁, _, rfl⟩ := List.mem_map.mp hc₀
    rcases c₁ with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
    · exact ⟨(0, false), (1, false), rfl, by decide⟩
    · refine ⟨(2 * l₁.1 + 2, l₁.2), (0, false), rfl, by dsimp; omega⟩
    · dsimp [Clause.relabel, List.map, fixTwoClause]
      split_ifs with h1 h2
      · refine ⟨(2 * l₁.1 + 2, l₁.2), (0, false), rfl, by dsimp; omega⟩
      · refine ⟨(2 * l₁.1 + 2, l₁.2), (0, true), rfl, by dsimp; omega⟩
      · exact ⟨_, _, rfl, h1⟩
    · exact ⟨(0, false), (1, false), rfl, by decide⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact ⟨_, _, rfl, by dsimp; omega⟩

theorem mem_vars_toBooleanMarketCNF {ψ : CNF ℕ} (h2 : ∀ c ∈ ψ, c.length ≤ 2) (w : ℕ) :
    w ∈ (toBooleanMarketCNF ψ).vars ↔
      w = 0 ∨ w = 1 ∨ (∃ v ∈ ψ.vars, w = 2 * v + 2) ∨
        (∃ i < ψ.length + 2, w = 2 * (i + 1) + 1) := by
  constructor
  · intro hw
    simp only [CNF.vars, List.mem_map, List.mem_flatten, toBooleanMarketCNF, List.mem_append] at hw
    obtain ⟨l, ⟨c, hc, hl⟩, rfl⟩ := hw
    rcases hc with (hc | hc) | hc
    · simp only [pin01CNF, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hl <;> rcases hl with rfl | rfl <;> simp
    · obtain ⟨c₀, hc₀, rfl⟩ := hc
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hc₀
      have hc₁_len := h2 c₁ hc₁
      rcases c₁ with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
      · simp only [Clause.relabel, List.map, fixTwoClause, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with rfl | rfl <;> simp
      · simp only [Clause.relabel, List.map, fixTwoClause, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with rfl | rfl
        · refine Or.inr (Or.inr (Or.inl ⟨l₁.1, ?_, rfl⟩))
          exact List.mem_map.mpr ⟨l₁, List.mem_flatten.mpr ⟨[l₁], hc₁, by simp⟩, rfl⟩
        · simp
      · dsimp [Clause.relabel, List.map, fixTwoClause] at hl
        split_ifs at hl with h1 h2'
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · refine Or.inr (Or.inr (Or.inl ⟨l₁.1, ?_, rfl⟩))
            exact List.mem_map.mpr ⟨l₁, List.mem_flatten.mpr ⟨[l₁, l₂], hc₁, by simp⟩, rfl⟩
          · simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · refine Or.inr (Or.inr (Or.inl ⟨l₁.1, ?_, rfl⟩))
            exact List.mem_map.mpr ⟨l₁, List.mem_flatten.mpr ⟨[l₁, l₂], hc₁, by simp⟩, rfl⟩
          · simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · refine Or.inr (Or.inr (Or.inl ⟨l₁.1, ?_, rfl⟩))
            exact List.mem_map.mpr ⟨l₁, List.mem_flatten.mpr ⟨[l₁, l₂], hc₁, by simp⟩, rfl⟩
          · refine Or.inr (Or.inr (Or.inl ⟨l₂.1, ?_, rfl⟩))
            exact List.mem_map.mpr ⟨l₂, List.mem_flatten.mpr ⟨[l₁, l₂], hc₁, by simp⟩, rfl⟩
      · simp at hc₁_len
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
      · simp
  · have hmem (c : Clause ℕ) (hc : c ∈ toBooleanMarketCNF ψ) (l : Literal ℕ) (hl : l ∈ c) :
        l.1 ∈ (toBooleanMarketCNF ψ).vars :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    rintro (rfl | rfl | ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact hmem [(0, true), (1, true)]
        (by simp [toBooleanMarketCNF, pin01CNF]) (0, true) (by simp)
    · exact hmem [(0, true), (1, true)]
        (by simp [toBooleanMarketCNF, pin01CNF]) (1, true) (by simp)
    · rw [CNF.vars, List.mem_map] at hv
      obtain ⟨l, hl, rfl⟩ := hv
      obtain ⟨c₁, hc₁, hlc₁⟩ := List.mem_flatten.mp hl
      have hc₁_len := h2 c₁ hc₁
      rcases c₁ with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
      · simp at hlc₁
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc₁
        subst hlc₁
        refine hmem (fixTwoClause (Clause.relabel (fun v ↦ 2 * v + 2) [l])) ?_
          (2 * l.1 + 2, l.2) (by simp [Clause.relabel, fixTwoClause, Prod.map])
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨[l], hc₁, rfl⟩, rfl⟩))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlc₁
        rcases hlc₁ with rfl | rfl
        · refine hmem (fixTwoClause (Clause.relabel (fun v ↦ 2 * v + 2) [l, l₂])) ?_
            (2 * l.1 + 2, l.2) ?_
          · exact List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨[l, l₂], hc₁, rfl⟩, rfl⟩))
          · dsimp [Clause.relabel, List.map, fixTwoClause, Prod.map]
            split_ifs <;> simp
        · by_cases heq1 : l₁.1 = l.1
          · rw [← heq1]
            refine hmem (fixTwoClause (Clause.relabel (fun v ↦ 2 * v + 2) [l₁, l])) ?_
              (2 * l₁.1 + 2, l₁.2) ?_
            · exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨[l₁, l], hc₁, rfl⟩, rfl⟩))
            · dsimp [Clause.relabel, List.map, fixTwoClause, Prod.map]
              split_ifs <;> simp
          · refine hmem (fixTwoClause (Clause.relabel (fun v ↦ 2 * v + 2) [l₁, l])) ?_
              (2 * l.1 + 2, l.2) ?_
            · exact List.mem_append_left _ (List.mem_append_right _
                (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨[l₁, l], hc₁, rfl⟩, rfl⟩))
            · dsimp [Clause.relabel, List.map, fixTwoClause, Prod.map]
              split_ifs with h1
              · exact absurd (by omega) heq1
              · exact absurd (by omega) heq1
              · simp
      · simp at hc₁_len
    · exact hmem [(2 * (i + 1) + 1, true), (0, false)]
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
        (2 * (i + 1) + 1, true) (by simp)

private theorem two_mul_add_five_lt_two_pow : ∀ L : ℕ, 2 * L + 5 < 2 ^ (L + 4)
  | 0 => by decide
  | L + 1 => by
    have ih := two_mul_add_five_lt_two_pow L
    have hpow : 2 ^ (L + 1 + 4) = 2 * 2 ^ (L + 4) := by rw [pow_succ, mul_comm]
    omega

theorem toBooleanMarketCNF_length_lt (ψ : CNF ℕ) :
    (toBooleanMarketCNF ψ).length < 2 ^ (toBooleanMarketCNF ψ).numVars := by
  have hlen : (toBooleanMarketCNF ψ).length = 2 * ψ.length + 5 := by
    simp [toBooleanMarketCNF, pin01CNF, padClauses, CNF.relabel]
    omega
  let S : Finset ℕ :=
    insert 0 (insert 1 ((Finset.range (ψ.length + 2)).image fun i ↦ 2 * (i + 1) + 1))
  have hS_sub : S ⊆ (toBooleanMarketCNF ψ).vars.toFinset := by
    intro w hw
    rw [List.mem_toFinset]
    have hmem (c : Clause ℕ) (hc : c ∈ toBooleanMarketCNF ψ) (l : Literal ℕ) (hl : l ∈ c) :
        l.1 ∈ (toBooleanMarketCNF ψ).vars :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with rfl | rfl | ⟨i, hi, rfl⟩
    · exact hmem [(0, true), (1, true)]
        (by simp [toBooleanMarketCNF, pin01CNF]) (0, true) (by simp)
    · exact hmem [(0, true), (1, true)]
        (by simp [toBooleanMarketCNF, pin01CNF]) (1, true) (by simp)
    · exact hmem [(2 * (i + 1) + 1, true), (0, false)]
        (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
        (2 * (i + 1) + 1, true) (by simp)
  have hS_card : S.card = ψ.length + 4 := by
    have hinj : Function.Injective (fun i : ℕ ↦ 2 * (i + 1) + 1) :=
      fun a b (h : 2 * (a + 1) + 1 = 2 * (b + 1) + 1) ↦ by omega
    have h0 : 0 ∉ insert 1 ((Finset.range (ψ.length + 2)).image fun i ↦ 2 * (i + 1) + 1) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or]
      exact ⟨by decide, fun ⟨i, _, h⟩ ↦ by omega⟩
    have h1 : 1 ∉ (Finset.range (ψ.length + 2)).image fun i ↦ 2 * (i + 1) + 1 := by
      simp only [Finset.mem_image, Finset.mem_range]
      rintro ⟨i, _, h⟩
      omega
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hnum : ψ.length + 4 ≤ (toBooleanMarketCNF ψ).numVars := by
    rw [← hS_card]
    exact Finset.card_le_card hS_sub
  have hpow : 2 ^ (ψ.length + 4) ≤ 2 ^ (toBooleanMarketCNF ψ).numVars :=
    Nat.pow_le_pow_right (by norm_num) hnum
  exact (hlen.trans_lt (two_mul_add_five_lt_two_pow ψ.length)).trans_le hpow

theorem eval_toBooleanMarketCNF_iff {ψ : CNF ℕ} (h2 : ∀ c ∈ ψ, c.length ≤ 2)
    (σ : ℕ → Bool) :
    (toBooleanMarketCNF ψ).eval σ = true ↔
      σ 0 = true ∧ σ 1 = true ∧
      (∀ i < ψ.length + 2, σ (2 * (i + 1) + 1) = true) ∧
      ψ.eval (fun v ↦ σ (2 * v + 2)) = true := by
  have hpin : pin01CNF.eval σ = true ↔ σ 0 = true ∧ σ 1 = true := by
    cases h0 : σ 0 <;> cases h1 : σ 1 <;>
      simp [pin01CNF, CNF.eval, Clause.eval, Literal.eval, h0, h1]
  have hpad : (padClauses ψ.length).eval σ = true ↔
      ∀ i < ψ.length + 2, (σ (2 * (i + 1) + 1) = true ∨ σ 0 = false) := by
    simp only [padClauses, CNF.eval, List.all_map, List.all_eq_true, List.mem_range,
      Function.comp_apply, Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true]
    constructor <;> intro h i hi
    · rcases h i hi with h1 | h0
      · exact Or.inl (by simpa using h1)
      · exact Or.inr (by simpa using h0)
    · rcases h i hi with h1 | h0
      · exact Or.inl (by simpa using h1)
      · exact Or.inr (by simpa using h0)
  have hmid (h0 : σ 0 = true) (h1 : σ 1 = true) :
      CNF.eval σ ((ψ.relabel (fun v ↦ 2 * v + 2)).map fixTwoClause) = true ↔
        ψ.eval (fun v ↦ σ (2 * v + 2)) = true := by
    simp only [CNF.eval, CNF.relabel, List.all_map, List.all_eq_true, Function.comp_apply]
    refine ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
    · have hfc := h c hc
      have hc_len := h2 c hc
      rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
      · simp [Clause.relabel, fixTwoClause, Clause.eval, Literal.eval, h0, h1] at hfc
      · simpa [Clause.relabel, fixTwoClause, Clause.eval, Literal.eval, h0] using hfc
      · dsimp [Clause.relabel, List.map, Prod.map, fixTwoClause] at hfc
        split_ifs at hfc with hv hb
        · have hv' : l₁.1 = l₂.1 := by omega
          have hb' : l₁.2 = l₂.2 := hb
          simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false] at hfc ⊢
          rcases Bool.or_eq_true_iff.mp hfc with hL | h0f
          · simp [hL]
          · simp [h0] at h0f
        · have hv' : l₁.1 = l₂.1 := by omega
          have hb' : l₁.2 = !l₂.2 := by
            cases hl1 : l₁.2 <;> cases hl2 : l₂.2 <;>
              first | rfl | exact absurd (hl1.trans hl2.symm) hb
          simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false, hv',
            hb']
          cases σ (2 * l₂.1 + 2) <;> cases l₂.2 <;> decide
        · simpa [Clause.eval, Literal.eval] using hfc
      · simp at hc_len
    · have hc_eval := h c hc
      have hc_len := h2 c hc
      rcases c with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
      · simp [Clause.eval] at hc_eval
      · simpa [Clause.relabel, fixTwoClause, Clause.eval, Literal.eval, h0] using hc_eval
      · dsimp [Clause.relabel, List.map, Prod.map, fixTwoClause]
        split_ifs with hv hb
        · have hv' : l₁.1 = l₂.1 := by omega
          simp only [Clause.eval, Literal.eval, List.any_cons, List.any_nil, Bool.or_false]
            at hc_eval ⊢
          rw [hv', hb, Bool.or_self] at hc_eval
          simp [hv', hb, hc_eval]
        · simp [Clause.eval, Literal.eval, h0]
        · simpa [Clause.eval, Literal.eval] using hc_eval
      · simp at hc_len
  simp only [toBooleanMarketCNF, CNF.eval_append]
  constructor
  · intro hev
    rw [Bool.and_eq_true, Bool.and_eq_true] at hev
    rcases hev with ⟨⟨hp, hm⟩, hpd⟩
    obtain ⟨h0, h1⟩ := hpin.mp hp
    refine ⟨h0, h1, fun i hi ↦ ?_, (hmid h0 h1).mp hm⟩
    rcases (hpad.mp hpd) i hi with ht | hf
    · exact ht
    · exact absurd (h0.symm.trans hf) (by decide)
  · rintro ⟨h0, h1, hpd, hψ⟩
    rw [Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hpin.mpr ⟨h0, h1⟩, (hmid h0 h1).mpr hψ⟩, hpad.mpr fun i hi ↦ Or.inl (hpd i hi)⟩

/-- Lift any assignment `σ` on `ℕ` to `toBooleanMarketCNF ψ` by pinning `0`, `1`, and odd
variables to `true`. -/
def liftMarketAssign (σ : ℕ → Bool) (w : ℕ) : Bool :=
  if w = 0 then true else if w % 2 = 1 then true else σ ((w - 2) / 2)

theorem liftMarketAssign_odd (σ : ℕ → Bool) (i : ℕ) :
    liftMarketAssign σ (2 * (i + 1) + 1) = true := by
  have hmod : (2 * (i + 1) + 1) % 2 = 1 := by omega
  simp [liftMarketAssign, hmod]

theorem liftMarketAssign_even (σ : ℕ → Bool) (v : ℕ) :
    liftMarketAssign σ (2 * v + 2) = σ v := by
  simp [liftMarketAssign]

/-- Explicit branching characterization of `liftMarketAssign`. -/
theorem liftMarketAssign_eq (σ : ℕ → Bool) (w : ℕ) :
    liftMarketAssign σ w =
      if decide (w = 0) = true then true
      else if decide (w % 2 = 1) = true then true
      else σ ((w - 2) / 2) := by
  simp [liftMarketAssign]

theorem toBooleanMarketCNF_modelCount {ψ : CNF ℕ} (h2 : ∀ c ∈ ψ, c.length ≤ 2) :
    (toBooleanMarketCNF ψ).modelCount = ψ.modelCount := by
  classical
  let φ' := toBooleanMarketCNF ψ
  let f (σ : ℕ → Bool) (v : ψ.vars.toFinset) : Bool := σ (2 * v.1 + 2)
  let P (τ : ψ.vars.toFinset → Bool) : Prop := ψ.eval (ψ.extendAssignment τ) = true
  change φ'.modelCount = (Finset.univ.filter P).card
  refine CNF.modelCount_eq_card_filter f P ?_ ?_
  · intro σ τ hσ hτ
    have hσ' := (eval_toBooleanMarketCNF_iff h2 σ).mp hσ
    have hτ' := (eval_toBooleanMarketCNF_iff h2 τ).mp hτ
    constructor
    · intro hfeq w hw
      rw [mem_vars_toBooleanMarketCNF h2] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hσ'.1.trans hτ'.1.symm
      · exact hσ'.2.1.trans hτ'.2.1.symm
      · exact congrFun hfeq ⟨v, List.mem_toFinset.mpr hv⟩
      · exact (hσ'.2.2.1 i hi).trans (hτ'.2.2.1 i hi).symm
    · intro hweq
      ext ⟨v, hv⟩
      exact hweq (2 * v + 2) ((mem_vars_toBooleanMarketCNF h2 (2 * v + 2)).mpr
        (Or.inr (Or.inr (Or.inl ⟨v, List.mem_toFinset.mp hv, rfl⟩))))
  · intro τ
    constructor
    · intro hP
      refine ⟨liftMarketAssign (ψ.extendAssignment τ), ?_, ?_⟩
      · rw [eval_toBooleanMarketCNF_iff h2]
        refine ⟨rfl, rfl, fun i _ ↦ liftMarketAssign_odd _ i, ?_⟩
        have hsub : (fun v ↦ liftMarketAssign (ψ.extendAssignment τ) (2 * v + 2)) =
            ψ.extendAssignment τ := funext (liftMarketAssign_even _)
        rw [hsub]
        exact hP
      · ext ⟨v, hv⟩
        simp [f, liftMarketAssign_even, CNF.extendAssignment_of_mem _ (List.mem_toFinset.mp hv)]
    · rintro ⟨σ, hσ, rfl⟩
      have hσ' := ((eval_toBooleanMarketCNF_iff h2 σ).mp hσ).2.2.2
      dsimp only [P]
      rw [← hσ']
      refine CNF.eval_congr fun v hv ↦ ?_
      simp [f, CNF.extendAssignment_of_mem _ hv]

theorem numVars_toBooleanMarketCNF_le_of_twoCNF {ψ : CNF ℕ}
    (h2 : ∀ c ∈ ψ, c.length ≤ 2) :
    (toBooleanMarketCNF ψ).numVars ≤ ψ.numVars + ψ.length + 4 := by
  have hsub : (toBooleanMarketCNF ψ).vars.toFinset ⊆
      insert 0 (insert 1 (ψ.vars.toFinset.image (fun v ↦ 2 * v + 2) ∪
        (Finset.range (ψ.length + 2)).image (fun i ↦ 2 * (i + 1) + 1))) := by
    intro w hw
    rw [List.mem_toFinset, mem_vars_toBooleanMarketCNF h2] at hw
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
      Finset.mem_range]
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨v, hv, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, rfl⟩))
  have hcard1 : (toBooleanMarketCNF ψ).numVars ≤
      (ψ.vars.toFinset.image (fun v ↦ 2 * v + 2)).card +
        ((Finset.range (ψ.length + 2)).image (fun i ↦ 2 * (i + 1) + 1)).card + 2 := by
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_insert_le 0 (insert 1 (ψ.vars.toFinset.image (fun v ↦ 2 * v + 2) ∪
      (Finset.range (ψ.length + 2)).image (fun i ↦ 2 * (i + 1) + 1)))
    have h2' := Finset.card_insert_le 1 (ψ.vars.toFinset.image (fun v ↦ 2 * v + 2) ∪
      (Finset.range (ψ.length + 2)).image (fun i ↦ 2 * (i + 1) + 1))
    have h3 := Finset.card_union_le (ψ.vars.toFinset.image (fun v ↦ 2 * v + 2))
      ((Finset.range (ψ.length + 2)).image (fun i ↦ 2 * (i + 1) + 1))
    dsimp only [CNF.numVars]
    omega
  have hcard2 : (ψ.vars.toFinset.image (fun v ↦ 2 * v + 2)).card ≤ ψ.numVars :=
    Finset.card_image_le
  have hcard3 : ((Finset.range (ψ.length + 2)).image (fun i ↦ 2 * (i + 1) + 1)).card ≤
      ψ.length + 2 :=
    Finset.card_image_le.trans (by simp)
  omega

end Normalization

end Papers.arxiv_2510_12952
