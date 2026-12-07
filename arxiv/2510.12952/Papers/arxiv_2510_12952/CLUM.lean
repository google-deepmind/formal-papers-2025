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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant Log Utility Market Makers (CLUM) and Constant Utility Market Makers (CUMM)

This module formalizes the background definitions and foundational properties of Constant Log
Utility Market Makers (CLUM) and additively separable symmetric Constant Utility Market Makers
(CUMM) from Sections 1.1, 2.3, and 3 of Papireddygari, Wang, Waggoner, and Pennock,
*"Efficiency of Constant Log Utility Market Makers"* (`arXiv:2510.12952`).

## Main definitions

* `Papers.arxiv_2510_12952.maxShares`: maximum share count `q_max = max_j q_j`.
* `Papers.arxiv_2510_12952.clumUtility`: average logarithmic utility
  `U(c) = (1 / N) * ∑ j, log (c - q j)` (`main.tex:327`).
* `Papers.arxiv_2510_12952.clumCost`: implicit CLUM cost function `C(q)` solving Equation (1)
  (`eqn:invariant`, `main.tex:326-328`).
* `Papers.arxiv_2510_12952.clumPrice`, `Papers.arxiv_2510_12952.clumSecurityPrice`:
  instantaneous prices of single outcomes and subset securities (`main.tex:330-341`).
* `Papers.arxiv_2510_12952.cummUtility`, `Papers.arxiv_2510_12952.cummPrice`: general
  additively separable symmetric CUMM utilities and instantaneous prices (`main.tex:456-472`).

## Main results

* `Papers.arxiv_2510_12952.existsUnique_clumCost`: existence and uniqueness of `C(q) > q_max`.
* `Papers.arxiv_2510_12952.clumCost_add_const`: translation invariance `C(q + a·1) = C(q) + a`.
* `Papers.arxiv_2510_12952.clumCost_convex`: convexity of the CLUM cost function `C`.
* `Papers.arxiv_2510_12952.clumCost_worst_case_loss`: constant worst-case loss bound `C₀`.
* `Papers.arxiv_2510_12952.hasDerivAt_clumCost_update`: `∂C/∂q_j = clumPrice C₀ q j`
  (correcting the sign typo `p_j = -∂C/∂q_j` in `main.tex:331`).
* `Papers.arxiv_2510_12952.clumCost_bounds`: Proposition `prop:Cbounds` (`main.tex:549-552`),
  `max C₀ q_max ≤ C(q) ≤ q_max + C₀`.
-/

public section

namespace Papers.arxiv_2510_12952

open Finset Filter Topology

section MaxShares

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- The maximum number of shares sold across all outcomes (`q_max`). -/
def maxShares (q : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q

/-- Every outcome share count is at most `maxShares q`. -/
theorem le_maxShares (q : Ω → ℝ) (j : Ω) : q j ≤ maxShares q :=
  Finset.le_sup' q (Finset.mem_univ j)

/-- Some outcome attains `maxShares q`. -/
theorem exists_eq_maxShares (q : Ω → ℝ) : ∃ j : Ω, q j = maxShares q := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  exact ⟨j, hj.symm⟩

/-- `maxShares q ≤ b` if and only if every coordinate satisfies `q j ≤ b`. -/
theorem maxShares_le_iff {q : Ω → ℝ} {b : ℝ} : maxShares q ≤ b ↔ ∀ j, q j ≤ b := by
  simp [maxShares, Finset.sup'_le_iff]

/-- If every share count is nonnegative, then `0 ≤ maxShares q`. -/
theorem maxShares_nonneg {q : Ω → ℝ} (hq : ∀ j, 0 ≤ q j) : 0 ≤ maxShares q := by
  obtain ⟨j⟩ := ‹Nonempty Ω›
  exact (hq j).trans (le_maxShares q j)

/-- The maximum of the zero share vector is `0`. -/
@[simp]
theorem maxShares_zero : maxShares (0 : Ω → ℝ) = 0 := by
  apply le_antisymm
  · exact maxShares_le_iff.mpr (fun _ ↦ le_rfl)
  · exact maxShares_nonneg (fun _ ↦ le_rfl)

/-- Adding a constant `a` to every coordinate shifts `maxShares` by `a`. -/
theorem maxShares_add_const (q : Ω → ℝ) (a : ℝ) :
    maxShares (fun j ↦ q j + a) = maxShares q + a := by
  apply le_antisymm
  · exact maxShares_le_iff.mpr fun j ↦ by linarith [le_maxShares q j]
  · obtain ⟨j, hj⟩ := exists_eq_maxShares q
    rw [← hj]
    exact le_maxShares (fun i ↦ q i + a) j

/-- Monotonicity of `maxShares` in the share vector. -/
theorem maxShares_mono {q₁ q₂ : Ω → ℝ} (h : ∀ j, q₁ j ≤ q₂ j) :
    maxShares q₁ ≤ maxShares q₂ :=
  maxShares_le_iff.mpr fun j ↦ (h j).trans (le_maxShares q₂ j)

end MaxShares

section CLUM

variable {Ω : Type*} [Fintype Ω]

/-- The average logarithmic utility `(1 / N) * ∑ j, log (c - q j)` appearing on the left-hand
side of Equation (1) (`eqn:invariant`, `main.tex:327`). -/
noncomputable def clumUtility (q : Ω → ℝ) (c : ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ j : Ω, Real.log (c - q j)

/-- Explicit formula for `clumUtility`. -/
theorem clumUtility_eq (q : Ω → ℝ) (c : ℝ) :
    clumUtility q c = (Fintype.card Ω : ℝ)⁻¹ * ∑ j : Ω, Real.log (c - q j) := by
  rw [clumUtility]

/-- `clumUtility q` is strictly increasing on `(maxShares q, ∞)`. -/
theorem clumUtility_strictMonoOn [Nonempty Ω] (q : Ω → ℝ) :
    StrictMonoOn (clumUtility q) (Set.Ioi (maxShares q)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold clumUtility
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hN)
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  have hpos₁ : 0 < c₁ - q j := sub_pos.mpr ((le_maxShares q j).trans_lt hc₁)
  exact Real.log_lt_log hpos₁ (by linarith)

private theorem continuousOn_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a : ι → ℝ} {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `clumUtility q` is continuous on `(maxShares q, ∞)`. -/
theorem continuousOn_clumUtility [Nonempty Ω] (q : Ω → ℝ) :
    ContinuousOn (clumUtility q) (Set.Ioi (maxShares q)) := by
  unfold clumUtility
  refine ContinuousOn.mul continuousOn_const (continuousOn_finset_sum_real _ fun j _ ↦ ?_)
  refine ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun c hc ↦ ?_
  exact ne_of_gt (sub_pos.mpr ((le_maxShares q j).trans_lt hc))

/-- Equation (1) (`eqn:invariant`, `main.tex:326-328`) admits a unique solution `c > maxShares q`
for every finite nonempty outcome space, every `C₀ > 0`, and every share vector `q : Ω → ℝ`. -/
theorem existsUnique_clumCost [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) :
    ∃! c : ℝ, maxShares q < c ∧ clumUtility q c = Real.log C₀ := by
  classical
  set N : ℕ := Fintype.card Ω
  have hN_pos : 0 < N := Fintype.card_pos
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  set qmax : ℝ := maxShares q
  set qmin : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  have hqmin_le : ∀ j, qmin ≤ q j := fun j ↦ Finset.inf'_le q (Finset.mem_univ j)
  obtain ⟨j₀, hj₀⟩ := exists_eq_maxShares q
  have hqmin_le_qmax : qmin ≤ qmax := (hqmin_le j₀).trans (le_of_eq hj₀)
  set S : ℝ := qmax - qmin
  have hS : 0 ≤ S := sub_nonneg.mpr hqmin_le_qmax
  have hSC₀ : 0 < S + C₀ := by linarith
  set δ : ℝ := min C₀ (C₀ ^ N / (S + C₀) ^ (N - 1))
  have hδ_pos : 0 < δ := lt_min hC₀ (by positivity)
  have hδ_le_C₀ : δ ≤ C₀ := min_le_left _ _
  have hδ_le_ratio : δ ≤ C₀ ^ N / (S + C₀) ^ (N - 1) := min_le_right _ _
  set a : ℝ := qmax + δ
  set b : ℝ := qmax + C₀
  have hab : a ≤ b := by linarith
  have ha_gt : qmax < a := lt_add_of_pos_right qmax hδ_pos
  have hsub : Set.Icc a b ⊆ Set.Ioi qmax := fun x hx ↦ ha_gt.trans_le hx.1
  have hcont : ContinuousOn (clumUtility q) (Set.Icc a b) :=
    (continuousOn_clumUtility q).mono hsub
  have hUa : clumUtility q a ≤ Real.log C₀ := by
    unfold clumUtility
    rw [inv_mul_le_iff₀ hNR]
    have hterm : ∀ j ∈ Finset.univ.erase j₀, Real.log (a - q j) ≤ Real.log (S + C₀) := by
      intro j _
      apply Real.log_le_log (sub_pos.mpr ((le_maxShares q j).trans_lt ha_gt))
      have := hqmin_le j
      linarith
    have hsum_le : ∑ j : Ω, Real.log (a - q j) ≤
        Real.log δ + ((N - 1 : ℕ) : ℝ) * Real.log (S + C₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hfirst : a - q j₀ = δ := by simp [a, hj₀, qmax]
      rw [hfirst]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, Real.log (a - q j) ≤
          ∑ _j ∈ Finset.univ.erase j₀, Real.log (S + C₀) := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, nsmul_eq_mul] at hrest
      linarith
    have hlogδ : Real.log δ ≤ (N : ℝ) * Real.log C₀ - ((N - 1 : ℕ) : ℝ) * Real.log (S + C₀) := by
      calc Real.log δ
          ≤ Real.log (C₀ ^ N / (S + C₀) ^ (N - 1)) := Real.log_le_log hδ_pos hδ_le_ratio
        _ = Real.log (C₀ ^ N) - Real.log ((S + C₀) ^ (N - 1)) :=
            Real.log_div (by positivity) (by positivity)
        _ = (N : ℝ) * Real.log C₀ - ((N - 1 : ℕ) : ℝ) * Real.log (S + C₀) := by
            rw [Real.log_pow, Real.log_pow]
    linarith
  have hUb : Real.log C₀ ≤ clumUtility q b := by
    unfold clumUtility
    rw [le_inv_mul_iff₀ hNR]
    have hterm : ∀ j : Ω, Real.log C₀ ≤ Real.log (b - q j) := fun j ↦
      Real.log_le_log hC₀ (by linarith [le_maxShares q j])
    calc (N : ℝ) * Real.log C₀ = ∑ _j : Ω, Real.log C₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j : Ω, Real.log (b - q j) := Finset.sum_le_sum fun j _ ↦ hterm j
  obtain ⟨c, hcIcc, hcEq⟩ := intermediate_value_Icc hab hcont ⟨hUa, hUb⟩
  refine ⟨c, ⟨hsub hcIcc, hcEq⟩, fun c' ⟨hc'gt, hc'eq⟩ ↦ ?_⟩
  exact (clumUtility_strictMonoOn q).injOn hc'gt (hsub hcIcc) (hc'eq.trans hcEq.symm)

/-- The CLUM cost function `C(q)` solving Equation (1) (`eqn:invariant`, `main.tex:326-328`),
defined as `0` outside the valid domain (`Nonempty Ω ∧ 0 < C₀`). -/
noncomputable def clumCost (C₀ : ℝ) (q : Ω → ℝ) : ℝ := by
  classical
  exact if h : Nonempty Ω ∧ 0 < C₀ then
    have : Nonempty Ω := h.1
    (existsUnique_clumCost h.2 q).choose
  else 0

/-- The CLUM cost strictly exceeds the maximum share count `maxShares q`. -/
theorem maxShares_lt_clumCost [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) :
    maxShares q < clumCost C₀ q := by
  have h : Nonempty Ω ∧ 0 < C₀ := ⟨‹Nonempty Ω›, hC₀⟩
  simpa [clumCost, h] using (existsUnique_clumCost hC₀ q).choose_spec.1.1

/-- Every share count `q j` is strictly less than `clumCost C₀ q`. -/
theorem lt_clumCost [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) (j : Ω) :
    q j < clumCost C₀ q :=
  (le_maxShares q j).trans_lt (maxShares_lt_clumCost hC₀ q)

/-- Every reserve `clumCost C₀ q - q j` is strictly positive. -/
theorem clumCost_sub_pos [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) (j : Ω) :
    0 < clumCost C₀ q - q j :=
  sub_pos.mpr (lt_clumCost hC₀ q j)

/-- The CLUM cost satisfies the constant log-utility invariant Equation (1) (`eqn:invariant`). -/
theorem clumUtility_clumCost [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) :
    clumUtility q (clumCost C₀ q) = Real.log C₀ := by
  have h : Nonempty Ω ∧ 0 < C₀ := ⟨‹Nonempty Ω›, hC₀⟩
  simpa [clumCost, h] using (existsUnique_clumCost hC₀ q).choose_spec.1.2

/-- Uniqueness characterization of `clumCost`: any `c > maxShares q` solving Equation (1) equals
`clumCost C₀ q`. -/
theorem clumCost_eq_of_clumUtility_eq [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q : Ω → ℝ} {c : ℝ}
    (hc : maxShares q < c) (heq : clumUtility q c = Real.log C₀) :
    clumCost C₀ q = c := by
  have h : Nonempty Ω ∧ 0 < C₀ := ⟨‹Nonempty Ω›, hC₀⟩
  have huniq := (existsUnique_clumCost hC₀ q).choose_spec.2 c ⟨hc, heq⟩
  simpa [clumCost, h] using huniq.symm

/-- For `c > maxShares q`, `clumCost C₀ q ≤ c` iff `log C₀ ≤ clumUtility q c`. -/
theorem clumCost_le_iff [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q : Ω → ℝ} {c : ℝ}
    (hc : maxShares q < c) :
    clumCost C₀ q ≤ c ↔ Real.log C₀ ≤ clumUtility q c := by
  rw [← clumUtility_clumCost hC₀ q]
  exact (clumUtility_strictMonoOn q).le_iff_le (maxShares_lt_clumCost hC₀ q) hc |>.symm

/-- For `c > maxShares q`, `c ≤ clumCost C₀ q` iff `clumUtility q c ≤ log C₀`. -/
theorem le_clumCost_iff [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q : Ω → ℝ} {c : ℝ}
    (hc : maxShares q < c) :
    c ≤ clumCost C₀ q ↔ clumUtility q c ≤ Real.log C₀ := by
  rw [← clumUtility_clumCost hC₀ q]
  exact (clumUtility_strictMonoOn q).le_iff_le hc (maxShares_lt_clumCost hC₀ q) |>.symm

/-- For `c > maxShares q`, `clumCost C₀ q < c` iff `log C₀ < clumUtility q c`. -/
theorem clumCost_lt_iff [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q : Ω → ℝ} {c : ℝ}
    (hc : maxShares q < c) :
    clumCost C₀ q < c ↔ Real.log C₀ < clumUtility q c := by
  rw [← clumUtility_clumCost hC₀ q]
  exact (clumUtility_strictMonoOn q).lt_iff_lt (maxShares_lt_clumCost hC₀ q) hc |>.symm

/-- For `c > maxShares q`, `c < clumCost C₀ q` iff `clumUtility q c < log C₀`. -/
theorem lt_clumCost_iff [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q : Ω → ℝ} {c : ℝ}
    (hc : maxShares q < c) :
    c < clumCost C₀ q ↔ clumUtility q c < Real.log C₀ := by
  rw [← clumUtility_clumCost hC₀ q]
  exact (clumUtility_strictMonoOn q).lt_iff_lt hc (maxShares_lt_clumCost hC₀ q) |>.symm

/-- At zero shares, the CLUM cost equals the initial reserve `C₀`. -/
theorem clumCost_zero [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) :
    clumCost C₀ (0 : Ω → ℝ) = C₀ := by
  apply clumCost_eq_of_clumUtility_eq hC₀ (by simpa using hC₀)
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [clumUtility, hN]

/-- Translation invariance: purchasing `a` shares of every outcome increases the CLUM cost by
exactly `a`. -/
theorem clumCost_add_const [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) (a : ℝ) :
    clumCost C₀ (fun j ↦ q j + a) = clumCost C₀ q + a := by
  apply clumCost_eq_of_clumUtility_eq hC₀
  · rw [maxShares_add_const]
    linarith [maxShares_lt_clumCost hC₀ q]
  · unfold clumUtility
    have hsub : ∀ j : Ω, clumCost C₀ q + a - (q j + a) = clumCost C₀ q - q j := fun _ ↦ by ring
    simp_rw [hsub]
    exact clumUtility_clumCost hC₀ q

/-- Constant-vector CLUM cost: `clumCost C₀ (fun _ ↦ a) = a + C₀`. -/
theorem clumCost_const [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (a : ℝ) :
    clumCost C₀ (fun _ : Ω ↦ a) = a + C₀ := by
  have h : (fun _ : Ω ↦ a) = (fun j : Ω ↦ (0 : Ω → ℝ) j + a) := by ext; simp
  rw [h, clumCost_add_const hC₀, clumCost_zero hC₀, add_comm]

/-- Monotonicity of `clumCost` in the share vector `q`. -/
theorem clumCost_mono [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q₁ q₂ : Ω → ℝ}
    (h : ∀ j, q₁ j ≤ q₂ j) :
    clumCost C₀ q₁ ≤ clumCost C₀ q₂ := by
  have hlt : maxShares q₁ < clumCost C₀ q₂ :=
    (maxShares_mono h).trans_lt (maxShares_lt_clumCost hC₀ q₂)
  rw [clumCost_le_iff hC₀ hlt, ← clumUtility_clumCost hC₀ q₂]
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold clumUtility
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  exact Real.log_le_log (clumCost_sub_pos hC₀ q₂ j) (by linarith [h j])

/-- Strict monotonicity of `clumCost` when `q₁ ≤ q₂` everywhere and strictly smaller at some
outcome. -/
theorem clumCost_strictMono_of_lt [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q₁ q₂ : Ω → ℝ}
    (hle : ∀ j, q₁ j ≤ q₂ j) (hlt : ∃ j, q₁ j < q₂ j) :
    clumCost C₀ q₁ < clumCost C₀ q₂ := by
  have hmax : maxShares q₁ < clumCost C₀ q₂ :=
    (maxShares_mono hle).trans_lt (maxShares_lt_clumCost hC₀ q₂)
  rw [clumCost_lt_iff hC₀ hmax, ← clumUtility_clumCost hC₀ q₂]
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold clumUtility
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hN)
  obtain ⟨j₀, hj₀⟩ := hlt
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · exact Real.log_le_log (clumCost_sub_pos hC₀ q₂ j) (by linarith [hle j])
  · exact Real.log_lt_log (clumCost_sub_pos hC₀ q₂ j₀) (by linarith)

/-- **Proposition `prop:Cbounds`** (`main.tex:549-552`):
For nonnegative share counts `q_j ≥ 0` and `C₀ > 0`, the CLUM cost satisfies
`max C₀ (maxShares q) ≤ C(q) ≤ maxShares q + C₀`. -/
theorem clumCost_bounds [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) {q : Ω → ℝ}
    (hq : ∀ j, 0 ≤ q j) :
    max C₀ (maxShares q) ≤ clumCost C₀ q ∧ clumCost C₀ q ≤ maxShares q + C₀ := by
  constructor
  · apply max_le
    · calc C₀ = clumCost C₀ (0 : Ω → ℝ) := (clumCost_zero hC₀).symm
        _ ≤ clumCost C₀ q := clumCost_mono hC₀ hq
    · exact le_of_lt (maxShares_lt_clumCost hC₀ q)
  · calc clumCost C₀ q ≤ clumCost C₀ (fun _ : Ω ↦ maxShares q) :=
          clumCost_mono hC₀ (le_maxShares q)
      _ = maxShares q + C₀ := clumCost_const hC₀ (maxShares q)

/-- Constant worst-case loss of CLUM (`main.tex:321`): for any realized outcome `ω` and any share
vector `q`, the market maker's net loss `q ω - (C(q) - C(0))` is strictly less than `C₀`. -/
theorem clumCost_worst_case_loss [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) (ω : Ω) :
    q ω - (clumCost C₀ q - clumCost C₀ (0 : Ω → ℝ)) < C₀ := by
  rw [clumCost_zero hC₀]
  linarith [lt_clumCost hC₀ q ω]

/-- The CLUM cost function `q ↦ clumCost C₀ q` is convex on `Ω → ℝ`. -/
theorem clumCost_convex [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ConvexOn ℝ Set.univ (clumCost (Ω := Ω) C₀) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  set c₁ := clumCost C₀ q₁
  set c₂ := clumCost C₀ q₂
  set c := a * c₁ + b * c₂
  set q := a • q₁ + b • q₂
  have hlt : ∀ j, q j < c := fun j ↦ by
    have h1 := clumCost_sub_pos hC₀ q₁ j
    have h2 := clumCost_sub_pos hC₀ q₂ j
    have hcomb : 0 < a * (c₁ - q₁ j) + b * (c₂ - q₂ j) := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb' : b = 1 := by linarith
        subst hb'; linarith
      · have : 0 ≤ b * (c₂ - q₂ j) := mul_nonneg hb (le_of_lt h2)
        have : 0 < a * (c₁ - q₁ j) := mul_pos ha' h1
        linarith
    change a * q₁ j + b * q₂ j < a * c₁ + b * c₂
    linarith
  have hmax : maxShares q < c := by
    obtain ⟨j, hj⟩ := exists_eq_maxShares q
    rw [← hj]
    exact hlt j
  change clumCost C₀ q ≤ c
  rw [clumCost_le_iff hC₀ hmax]
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : ∀ j, a * Real.log (c₁ - q₁ j) + b * Real.log (c₂ - q₂ j) ≤
      Real.log (c - q j) := fun j ↦ by
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (clumCost_sub_pos hC₀ q₁ j) (clumCost_sub_pos hC₀ q₂ j) ha hb hab
    have heq : a * (c₁ - q₁ j) + b * (c₂ - q₂ j) = c - q j := by
      simp only [c, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← heq]
    simpa [c₁, c₂, smul_eq_mul] using hconc
  have hcombU : a * clumUtility q₁ c₁ + b * clumUtility q₂ c₂ = Real.log C₀ := by
    rw [clumUtility_clumCost hC₀ q₁, clumUtility_clumCost hC₀ q₂, ← add_mul, hab, one_mul]
  rw [← hcombU]
  unfold clumUtility
  calc a * ((Fintype.card Ω : ℝ)⁻¹ * ∑ j, Real.log (c₁ - q₁ j)) +
        b * ((Fintype.card Ω : ℝ)⁻¹ * ∑ j, Real.log (c₂ - q₂ j))
      = (Fintype.card Ω : ℝ)⁻¹ *
          ∑ j, (a * Real.log (c₁ - q₁ j) + b * Real.log (c₂ - q₂ j)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ j, Real.log (c - q j) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hlog j) (by positivity)

/-- Instantaneous CLUM price of single outcome `j` (`main.tex:330-333`):
`p_j = (C(q) - q_j)⁻¹ / ∑_i (C(q) - q_i)⁻¹`. -/
noncomputable def clumPrice (C₀ : ℝ) (q : Ω → ℝ) (j : Ω) : ℝ :=
  (clumCost C₀ q - q j)⁻¹ / ∑ i : Ω, (clumCost C₀ q - q i)⁻¹

/-- Instantaneous CLUM price of a subset security `s` (`main.tex:338-341`). -/
noncomputable def clumSecurityPrice (C₀ : ℝ) (q : Ω → ℝ) (s : Finset Ω) : ℝ :=
  ∑ j ∈ s, clumPrice C₀ q j

/-- The denominator `∑ i, (C(q) - q_i)⁻¹` of `clumPrice` is strictly positive. -/
theorem sum_inv_clumCost_sub_pos [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) :
    0 < ∑ i : Ω, (clumCost C₀ q - q i)⁻¹ :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (clumCost_sub_pos hC₀ q i)) Finset.univ_nonempty

/-- Every instantaneous outcome price `clumPrice C₀ q j` is strictly positive. -/
theorem clumPrice_pos [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) (j : Ω) :
    0 < clumPrice C₀ q j :=
  div_pos (inv_pos.mpr (clumCost_sub_pos hC₀ q j)) (sum_inv_clumCost_sub_pos hC₀ q)

/-- Every instantaneous outcome price `clumPrice C₀ q j` is at most `1`. -/
theorem clumPrice_le_one [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) (j : Ω) :
    clumPrice C₀ q j ≤ 1 := by
  unfold clumPrice
  refine div_le_one_of_le₀ ?_ (le_of_lt (sum_inv_clumCost_sub_pos hC₀ q))
  exact Finset.single_le_sum (fun i _ ↦ inv_nonneg.mpr (le_of_lt (clumCost_sub_pos hC₀ q i)))
    (Finset.mem_univ j)

/-- Instantaneous outcome prices form a probability distribution (sum to `1`). -/
theorem sum_clumPrice [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) :
    ∑ j : Ω, clumPrice C₀ q j = 1 := by
  unfold clumPrice
  rw [← Finset.sum_div, div_self (ne_of_gt (sum_inv_clumCost_sub_pos hC₀ q))]

/-- Formula for `clumSecurityPrice` as a ratio of sums (`main.tex:339`). -/
theorem clumSecurityPrice_eq_div (C₀ : ℝ) (q : Ω → ℝ) (s : Finset Ω) :
    clumSecurityPrice C₀ q s =
      (∑ j ∈ s, (clumCost C₀ q - q j)⁻¹) / ∑ i : Ω, (clumCost C₀ q - q i)⁻¹ := by
  unfold clumSecurityPrice clumPrice
  rw [Finset.sum_div]

/-- Reciprocal of a single-outcome CLUM price (`main.tex:409`). -/
theorem inv_clumPrice_eq (C₀ : ℝ) (q : Ω → ℝ) (ω : Ω) :
    (clumPrice C₀ q ω)⁻¹ = ∑ i : Ω, (clumCost C₀ q - q ω) / (clumCost C₀ q - q i) := by
  unfold clumPrice
  rw [inv_div, div_inv_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_inv_mul, mul_comm]

/-- For a 1-outcome space, `clumCost C₀ q = q j + C₀`. -/
private theorem clumCost_eq_add_of_card_one [Nonempty Ω] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (h1 : Fintype.card Ω = 1) (q : Ω → ℝ) (j : Ω) :
    clumCost C₀ q = q j + C₀ := by
  have : Subsingleton Ω := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
  have hconst : q = fun _ ↦ q j := funext fun i ↦ congrArg q (Subsingleton.elim i j)
  rw [hconst, clumCost_const hC₀]

/-- `t ↦ clumCost C₀ (Function.update q j t)` is 1-Lipschitz and hence continuous. -/
private theorem continuous_clumCost_update [Nonempty Ω] [DecidableEq Ω] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (q : Ω → ℝ) (j : Ω) :
    Continuous (fun t : ℝ ↦ clumCost C₀ (Function.update q j t)) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have hbound : ∀ u v : ℝ, u ≤ v →
      clumCost C₀ (Function.update q j v) - clumCost C₀ (Function.update q j u) ≤ v - u := by
    intro u v huv
    have hle : ∀ i, Function.update q j v i ≤ Function.update q j u i + (v - u) := by
      intro i
      by_cases hi : i = j
      · subst hi; simp
      · simp [hi]; linarith
    have hm := clumCost_mono hC₀ hle
    rw [clumCost_add_const hC₀] at hm
    linarith
  rcases le_total x t with hxt | htx
  · have h0 : 0 ≤ clumCost C₀ (Function.update q j t) - clumCost C₀ (Function.update q j x) :=
      sub_nonneg.mpr (clumCost_mono hC₀ fun i ↦ by by_cases hi : i = j <;> simp [hi, hxt])
    rw [abs_of_nonneg h0]
    exact (hbound x t hxt).trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr hxt)] at ht)
  · have h0 : clumCost C₀ (Function.update q j t) - clumCost C₀ (Function.update q j x) ≤ 0 :=
      sub_nonpos.mpr (clumCost_mono hC₀ fun i ↦ by by_cases hi : i = j <;> simp [hi, htx])
    rw [abs_of_nonpos h0, neg_sub]
    have htx' : x - t < ε := by
      have : |t - x| = x - t := by rw [abs_of_nonpos (sub_nonpos.mpr htx), neg_sub]
      linarith
    exact (hbound t x htx).trans_lt htx'

/-- **Instantaneous price equals the positive partial derivative** (`∂C/∂q_j = p_j`):
this formalizes the identity in `main.tex:330-333` with the mathematically correct positive sign
(correcting the minus sign typo `p_j = -∂C/∂q_j` in `main.tex:331`). -/
theorem hasDerivAt_clumCost_update [Nonempty Ω] [DecidableEq Ω] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (q : Ω → ℝ) (j : Ω) :
    HasDerivAt (fun t : ℝ ↦ clumCost C₀ (Function.update q j t)) (clumPrice C₀ q j) (q j) := by
  by_cases hcard : Fintype.card Ω = 1
  · have : Subsingleton Ω := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    have hfun : (fun t : ℝ ↦ clumCost C₀ (Function.update q j t)) = fun t ↦ t + C₀ := by
      ext t
      rw [clumCost_eq_add_of_card_one hC₀ hcard _ j, Function.update_self]
    have hp : clumPrice C₀ q j = 1 := by
      have hsum := sum_clumPrice hC₀ q
      rwa [Fintype.sum_subsingleton _ j] at hsum
    rw [hfun, hp]
    simpa using (hasDerivAt_id (q j)).add_const C₀
  · set f : ℝ → ℝ := fun t ↦ clumCost C₀ (Function.update q j t)
    have hf_cont : Continuous f := continuous_clumCost_update hC₀ q j
    have hf_at : f (q j) = clumCost C₀ q := by simp [f]
    let R : ℝ → ℝ → ℝ := fun u₀ u ↦
      if u = u₀ then u₀⁻¹ else (Real.log u - Real.log u₀) / (u - u₀)
    have hR_eq : ∀ u₀ u : ℝ, Real.log u - Real.log u₀ = R u₀ u * (u - u₀) := by
      intro u₀ u
      by_cases h : u = u₀
      · subst h; simp [R]
      · simp only [R, h, ↓reduceIte, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
    have hR_tendsto : ∀ {u₀ : ℝ}, 0 < u₀ → Tendsto (R u₀) (𝓝 u₀) (𝓝 u₀⁻¹) := by
      intro u₀ hu₀
      have hd : HasDerivAt Real.log u₀⁻¹ u₀ := Real.hasDerivAt_log (ne_of_gt hu₀)
      have hslope := Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hstep⟩ := hslope ε hε
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      by_cases heq : u = u₀
      · subst heq; simpa [R] using hε
      · have hs := hstep (show u ∈ ({u₀}ᶜ : Set ℝ) from heq) hu
        simpa [R, heq, slope_def_field] using hs
    have hsum_zero : ∀ t : ℝ,
        ∑ i : Ω, (Real.log (f t - Function.update q j t i) - Real.log (f (q j) - q i)) = 0 := by
      intro t
      have hN : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h1 := clumUtility_clumCost hC₀ (Function.update q j t)
      have h2 := clumUtility_clumCost hC₀ q
      unfold clumUtility at h1 h2
      have heq : ∑ i : Ω, Real.log (f t - Function.update q j t i) =
          ∑ i : Ω, Real.log (f (q j) - q i) := by
        have := h1.trans h2.symm
        simpa [f, hf_at, hN] using mul_left_cancel₀ (inv_ne_zero hN) this
      rw [Finset.sum_sub_distrib, heq, sub_self]
    let g : Ω → ℝ → ℝ := fun i t ↦ R (f (q j) - q i) (f t - Function.update q j t i)
    let D : ℝ → ℝ := fun t ↦ ∑ i : Ω, g i t
    have hg_tendsto : ∀ i : Ω, Tendsto (g i) (𝓝 (q j)) (𝓝 (clumCost C₀ q - q i)⁻¹) := by
      intro i
      have hpos : 0 < f (q j) - q i := by
        rw [hf_at]; exact clumCost_sub_pos hC₀ q i
      have harg : Tendsto (fun t ↦ f t - Function.update q j t i) (𝓝 (q j))
          (𝓝 (f (q j) - q i)) := by
        by_cases hi : i = j
        · subst hi
          have hsub := hf_cont.continuousAt.tendsto.sub (tendsto_id (x := 𝓝 (q i)))
          simpa [Function.update_self] using hsub
        · simp only [Function.update_of_ne hi]
          exact hf_cont.continuousAt.tendsto.sub tendsto_const_nhds
      have hcomp := (hR_tendsto hpos).comp harg
      simpa [g, hf_at, Function.comp_def] using hcomp
    have hD_tendsto : Tendsto D (𝓝 (q j)) (𝓝 (∑ i : Ω, (clumCost C₀ q - q i)⁻¹)) :=
      tendsto_finset_sum_real _ fun i _ ↦ hg_tendsto i
    have hD_pos : 0 < ∑ i : Ω, (clumCost C₀ q - q i)⁻¹ := sum_inv_clumCost_sub_pos hC₀ q
    have hratio_tendsto : Tendsto (fun t ↦ g j t / D t) (𝓝 (q j)) (𝓝 (clumPrice C₀ q j)) :=
      (hg_tendsto j).div hD_tendsto (ne_of_gt hD_pos)
    have hlin : ∀ t : ℝ, D t * (f t - f (q j)) = g j t * (t - q j) := by
      intro t
      have hz := hsum_zero t
      have hterm : ∀ i : Ω,
          Real.log (f t - Function.update q j t i) - Real.log (f (q j) - q i) =
            g i t * (f t - f (q j)) - (if i = j then g j t * (t - q j) else 0) := by
        intro i
        rw [hR_eq]
        by_cases hi : i = j
        · subst hi; simp [g]; ring
        · simp [g, hi]
      have hz' : ∑ i : Ω, g i t * (f t - f (q j)) -
          ∑ i : Ω, (if i = j then g j t * (t - q j) else 0) = 0 := by
        rw [← Finset.sum_sub_distrib]
        exact (Finset.sum_congr rfl fun i _ ↦ (hterm i).symm).trans hz
      rw [← Finset.sum_mul, Finset.sum_ite_eq'] at hz'
      simp only [Finset.mem_univ, ↓reduceIte] at hz'
      change D t * (f t - f (q j)) = g j t * (t - q j)
      linarith
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hratio_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hD_tendsto.eventually (lt_mem_nhds hD_pos))] with t ht hDt
    have ht_ne : t - q j ≠ 0 := sub_ne_zero.mpr ht
    have hDt_ne : D t ≠ 0 := ne_of_gt hDt
    simp only [slope_def_field]
    have hrel := hlin t
    rw [div_eq_div_iff hDt_ne ht_ne]
    linarith

/-- Disproof of the minus-sign typo `p_j = -∂C/∂q_j` in `main.tex:331`: since `p_j > 0` and
`∂C/∂q_j = p_j > 0`, `clumPrice C₀ q j` is never equal to `-deriv (fun t ↦ C(update q j t)) (q j)`.
-/
theorem clumPrice_ne_neg_deriv [Nonempty Ω] [DecidableEq Ω] {C₀ : ℝ} (hC₀ : 0 < C₀)
    (q : Ω → ℝ) (j : Ω) :
    clumPrice C₀ q j ≠ -deriv (fun t : ℝ ↦ clumCost C₀ (Function.update q j t)) (q j) := by
  rw [(hasDerivAt_clumCost_update hC₀ q j).deriv]
  linarith [clumPrice_pos hC₀ q j]

end CLUM

section CUMM

variable {Ω : Type*} [Fintype Ω]

/-- Additively separable, symmetric Constant Utility Market Maker utility
`(1 / N) * ∑ j, φ (c - q j)` (`main.tex:459-470`). -/
noncomputable def cummUtility (φ : ℝ → ℝ) (q : Ω → ℝ) (c : ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ j : Ω, φ (c - q j)

/-- Explicit formula for `cummUtility`. -/
theorem cummUtility_eq (φ : ℝ → ℝ) (q : Ω → ℝ) (c : ℝ) :
    cummUtility φ q c = (Fintype.card Ω : ℝ)⁻¹ * ∑ j : Ω, φ (c - q j) := by
  rw [cummUtility]

/-- Instantaneous price of outcome `j` in a symmetric additively separable CUMM with marginal
utility `φ'` at cost level `C` (`main.tex:470`). -/
noncomputable def cummPrice (φ' : ℝ → ℝ) (q : Ω → ℝ) (C : ℝ) (j : Ω) : ℝ :=
  φ' (C - q j) / ∑ i : Ω, φ' (C - q i)

/-- Every instantaneous CUMM outcome price `cummPrice φ' q C j` is strictly positive when `φ'` is
strictly positive on every `C - q i`. -/
theorem cummPrice_pos [Nonempty Ω] {φ' : ℝ → ℝ} {q : Ω → ℝ} {C : ℝ}
    (hpos : ∀ i, 0 < φ' (C - q i)) (j : Ω) :
    0 < cummPrice φ' q C j := by
  unfold cummPrice
  exact div_pos (hpos j) (Finset.sum_pos (fun i _ ↦ hpos i) Finset.univ_nonempty)

/-- Every instantaneous CUMM outcome price `cummPrice φ' q C j` is at most `1` when `φ'` is
nonnegative on every `C - q i`. -/
theorem cummPrice_le_one {φ' : ℝ → ℝ} {q : Ω → ℝ} {C : ℝ}
    (hnonneg : ∀ i, 0 ≤ φ' (C - q i)) (j : Ω) :
    cummPrice φ' q C j ≤ 1 := by
  unfold cummPrice
  exact div_le_one_of_le₀ (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ j))
    (Finset.sum_nonneg fun i _ ↦ hnonneg i)

/-- `cummUtility φ q` is strictly increasing on `(maxShares q, ∞)` whenever `φ` is strictly
increasing on `(0, ∞)`. -/
theorem cummUtility_strictMonoOn [Nonempty Ω] {φ : ℝ → ℝ}
    (hφ : StrictMonoOn φ (Set.Ioi 0)) (q : Ω → ℝ) :
    StrictMonoOn (cummUtility φ q) (Set.Ioi (maxShares q)) := by
  intro c₁ hc₁ c₂ hc₂ hlt
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold cummUtility
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr hN)
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro j _
  exact hφ (sub_pos.mpr ((le_maxShares q j).trans_lt hc₁))
    (sub_pos.mpr ((le_maxShares q j).trans_lt hc₂)) (by linarith)

/-- Existence and uniqueness of the CUMM cost function `C(q) > maxShares q` solving
`cummUtility φ q c = φ C₀`, under the Inada condition `Tendsto φ (𝓝[>] 0) atBot`. -/
theorem existsUnique_cummCost [Nonempty Ω] {φ : ℝ → ℝ}
    (hmono : StrictMonoOn φ (Set.Ioi 0))
    (hcont : ContinuousOn φ (Set.Ioi 0))
    (hinada : Tendsto φ (𝓝[>] 0) atBot)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℝ) :
    ∃! c : ℝ, maxShares q < c ∧ cummUtility φ q c = φ C₀ := by
  classical
  set N : ℕ := Fintype.card Ω
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  set qmax : ℝ := maxShares q
  set qmin : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  have hqmin_le : ∀ j, qmin ≤ q j := fun j ↦ Finset.inf'_le q (Finset.mem_univ j)
  obtain ⟨j₀, hj₀⟩ := exists_eq_maxShares q
  have hS : 0 ≤ qmax - qmin := sub_nonneg.mpr ((hqmin_le j₀).trans (le_of_eq hj₀))
  set M : ℝ := (N : ℝ) * φ C₀ - ((N - 1 : ℕ) : ℝ) * φ (qmax - qmin + C₀)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), φ δ ≤ M := hinada.eventually (eventually_le_atBot M)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  set δ : ℝ := min C₀ (r / 2)
  have hδ_pos : 0 < δ := lt_min hC₀ (half_pos hr_pos)
  have hδ_le_C₀ : δ ≤ C₀ := min_le_left _ _
  have hφδ : φ δ ≤ M := hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)) hδ_pos
  set a : ℝ := qmax + δ
  set b : ℝ := qmax + C₀
  have hab : a ≤ b := by linarith
  have ha_gt : qmax < a := lt_add_of_pos_right qmax hδ_pos
  have hsub : Set.Icc a b ⊆ Set.Ioi qmax := fun x hx ↦ ha_gt.trans_le hx.1
  have hcontU : ContinuousOn (cummUtility φ q) (Set.Icc a b) := by
    unfold cummUtility
    refine ContinuousOn.mul continuousOn_const (continuousOn_finset_sum_real _ fun j _ ↦ ?_)
    exact hcont.comp (continuousOn_id.sub continuousOn_const) fun c hc ↦
      sub_pos.mpr ((le_maxShares q j).trans_lt (hsub hc))
  have hUa : cummUtility φ q a ≤ φ C₀ := by
    unfold cummUtility
    rw [inv_mul_le_iff₀ hNR]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hfirst : a - q j₀ = δ := by simp [a, hj₀, qmax]
    rw [hfirst]
    have hterm : ∀ j ∈ Finset.univ.erase j₀, φ (a - q j) ≤ φ (qmax - qmin + C₀) := by
      intro j _
      have hpos1 : 0 < a - q j := sub_pos.mpr ((le_maxShares q j).trans_lt ha_gt)
      have hpos2 : 0 < qmax - qmin + C₀ := by linarith
      have hle : a - q j ≤ qmax - qmin + C₀ := by linarith [hqmin_le j]
      exact hmono.monotoneOn hpos1 hpos2 hle
    have hrest : ∑ j ∈ Finset.univ.erase j₀, φ (a - q j) ≤
        ((N - 1 : ℕ) : ℝ) * φ (qmax - qmin + C₀) := by
      calc ∑ j ∈ Finset.univ.erase j₀, φ (a - q j)
          ≤ ∑ _j ∈ Finset.univ.erase j₀, φ (qmax - qmin + C₀) := Finset.sum_le_sum hterm
        _ = ((N - 1 : ℕ) : ℝ) * φ (qmax - qmin + C₀) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
              Finset.card_univ, nsmul_eq_mul]
    linarith
  have hUb : φ C₀ ≤ cummUtility φ q b := by
    unfold cummUtility
    rw [le_inv_mul_iff₀ hNR]
    calc (N : ℝ) * φ C₀ = ∑ _j : Ω, φ C₀ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ j : Ω, φ (b - q j) := Finset.sum_le_sum fun j _ ↦ by
          have hj : q j ≤ qmax := le_maxShares q j
          have hpos : 0 < b - q j := by linarith
          have hle : C₀ ≤ b - q j := by linarith
          exact hmono.monotoneOn hC₀ hpos hle
  obtain ⟨c, hcIcc, hcEq⟩ := intermediate_value_Icc hab hcontU ⟨hUa, hUb⟩
  refine ⟨c, ⟨hsub hcIcc, hcEq⟩, fun c' ⟨hc'gt, hc'eq⟩ ↦ ?_⟩
  exact (cummUtility_strictMonoOn hmono q).injOn hc'gt (hsub hcIcc) (hc'eq.trans hcEq.symm)

/-- Reciprocal of a CUMM outcome price (`main.tex:471`). -/
theorem inv_cummPrice_eq {φ' : ℝ → ℝ} {q : Ω → ℝ} {C : ℝ} {ω : Ω} :
    (cummPrice φ' q C ω)⁻¹ = ∑ i : Ω, φ' (C - q i) / φ' (C - q ω) := by
  unfold cummPrice
  rw [inv_div, Finset.sum_div]

end CUMM

end Papers.arxiv_2510_12952
