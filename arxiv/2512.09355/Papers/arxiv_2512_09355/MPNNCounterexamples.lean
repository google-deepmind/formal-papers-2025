module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junru Zhou, Yicheng Wang, Pan Li,
   "Branching Strategies Based on Subgraph GNNs: A Study on Theoretical Promise versus Practical
   Reality", arXiv:2512.09355 (v1), https://arxiv.org/abs/2512.09355. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09355.MPNNApproximation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Necessity Counterexamples and Non-Vacuity Witnesses for Theorem 3

This module collects the necessity counterexamples for omitted hypotheses of Theorem 3
(`main.tex:365-374`) and the joint non-vacuity witness for Theorems 2 and 3:
1. `not_exists_isLPOptimal_infeasible` and `not_exists_isLPOptimal_unbounded`: necessity of finite
   LP optimal values (`P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥`).
2. `not_thm_sol_infinite_measure`: necessity of finite measure (`μ D < ⊤`) for ReLU MPNNs.
3. `thm_obj_and_sol_nonvacuity_witness`: joint non-vacuity witness on `nonvacuityLP`.
-/

public section

namespace Papers.arxiv_2512_09355

open scoped Matrix Topology ENNReal
open NeuralNetwork MeasureTheory
open StandardMILP (isLPFeasible_iff isLPOptimal_def lpOptVal_eq_coe_of_isLPOptimal)
open BipartiteMPNN (layerStates_zero layerStates_succ eval_def isMLP_def)
open Finset (mem_univ single_le_sum sum_le_sum sum_nonneg)
open WithLp (toLp toLp_add toLp_sum)

/-! ### Necessity Counterexamples for Omitted Hypotheses of Theorem 3 -/

/-- Infeasible `1 × 1` LP (`x₀ ≤ -1` and `x₀ ≥ 0`). -/
def infeasibleLP : StandardMILP 1 1 where
  c := ![1]; A := Matrix.of ![![1]]; b := ![-1]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0; hr := Nat.zero_le 1

/-- Unbounded-below `0 × 1` LP (`min -x₀` subject to `x₀ ≥ 0`). -/
def unboundedLP : StandardMILP 0 1 where
  c := ![-1]; A := 0; b := 0
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ); u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0; hr := Nat.zero_le 1

/-- An infeasible LP admits no optimal solution in `ℝ^n`. -/
theorem not_exists_isLPOptimal_infeasible : ¬ ∃ x : Fin 1 → ℝ, infeasibleLP.IsLPOptimal x := by
  rintro ⟨x, hx⟩
  rw [isLPOptimal_def, isLPFeasible_iff] at hx
  have h1 := hx.1.1 0
  have h2 := (hx.1.2 0).1
  simp only [infeasibleLP, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_fin_one, one_mul, WithBot.coe_le_coe] at h1 h2
  linarith

/-- An unbounded-below LP admits no optimal solution in `ℝ^n`. -/
theorem not_exists_isLPOptimal_unbounded : ¬ ∃ x : Fin 1 → ℝ, unboundedLP.IsLPOptimal x := by
  rintro ⟨x, hx⟩
  rw [isLPOptimal_def] at hx
  let x' : Fin 1 → ℝ := ![max (x 0) 0 + 1]
  have hx' : unboundedLP.IsLPFeasible x' := by
    rw [isLPFeasible_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    fin_cases j
    have hge : ((0 : ℝ) : WithBot ℝ) ≤ ((x' 0 : ℝ) : WithBot ℝ) :=
      WithBot.coe_le_coe.mpr (by dsimp [x']; linarith [le_max_right (x 0) 0])
    simpa [unboundedLP, x'] using hge
  have hle := hx.2 x' hx'
  simp only [unboundedLP, dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, neg_mul, one_mul,
    x'] at hle
  linarith [le_max_left (x 0) 0]

private noncomputable def infRayLP (k : ℕ) : StandardMILP 1 1 where
  c := ![1]
  A := Matrix.of ![![-(1 / ((k : ℝ) + 1))]]
  b := ![-((k : ℝ) + 1)]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
  u := fun _ ↦ (⊤ : WithTop ℝ)
  r := 0
  hr := Nat.zero_le 1

private lemma infRayLP_injective : Function.Injective infRayLP := by
  intro k₁ k₂ h
  have hb := congrFun (congrArg StandardMILP.b h) 0
  simp only [infRayLP, Matrix.cons_val_zero, neg_inj, add_left_inj, Nat.cast_inj] at hb
  exact hb

private lemma infRayLP_isLPFeasible_iff (k : ℕ) (x : Fin 1 → ℝ) :
    (infRayLP k).IsLPFeasible x ↔ ((k : ℝ) + 1) ^ 2 ≤ x 0 := by
  rw [isLPFeasible_iff]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [infRayLP, Pi.le_def, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_fin_one, WithBot.coe_le_coe, le_top, and_true]
  constructor
  · rintro ⟨hA, _⟩
    have hmul : (k : ℝ) + 1 ≤ (1 / ((k : ℝ) + 1)) * x 0 := by linarith
    have hdiv : (k : ℝ) + 1 ≤ x 0 / ((k : ℝ) + 1) := by
      simpa [one_div, div_eq_inv_mul, mul_comm] using hmul
    rw [le_div_iff₀ hk] at hdiv
    nlinarith
  · intro hx
    have hx0 : 0 ≤ x 0 := by nlinarith
    have hdiv : (k : ℝ) + 1 ≤ x 0 / ((k : ℝ) + 1) := (le_div_iff₀ hk).mpr (by nlinarith)
    have hmul : (k : ℝ) + 1 ≤ (1 / ((k : ℝ) + 1)) * x 0 := by
      simpa [one_div, div_eq_inv_mul, mul_comm] using hdiv
    exact ⟨by linarith, hx0⟩

private lemma infRayLP_props (k : ℕ) :
    (infRayLP k).r = 0 ∧
      ((infRayLP k).lpOptVal ≠ ⊤ ∧ (infRayLP k).lpOptVal ≠ ⊥) ∧
      minNormOptSol (infRayLP k) 0 = ((k : ℝ) + 1) ^ 2 := by
  let x₀ : Fin 1 → ℝ := ![((k : ℝ) + 1) ^ 2]
  have hx₀_opt : (infRayLP k).IsLPOptimal x₀ := by
    rw [isLPOptimal_def, infRayLP_isLPFeasible_iff]
    refine ⟨le_rfl, fun x' hx' ↦ ?_⟩
    rw [infRayLP_isLPFeasible_iff] at hx'
    simpa [infRayLP, dotProduct, Fin.sum_univ_one, x₀] using hx'
  have hval : (infRayLP k).lpOptVal = ((((k : ℝ) + 1) ^ 2 : ℝ) : EReal) := by
    simpa [infRayLP, dotProduct, Fin.sum_univ_one, x₀] using
      lpOptVal_eq_coe_of_isLPOptimal hx₀_opt
  have hfin : (infRayLP k).lpOptVal ≠ ⊤ ∧ (infRayLP k).lpOptVal ≠ ⊥ := by
    rw [hval]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hopt_min := minNormOptSol_isLPOptimal hfin
  have hx_ge : ((k : ℝ) + 1) ^ 2 ≤ minNormOptSol (infRayLP k) 0 :=
    (infRayLP_isLPFeasible_iff k _).mp ((isLPOptimal_def _ _).mp hopt_min).1
  have hx_le : minNormOptSol (infRayLP k) 0 ≤ ((k : ℝ) + 1) ^ 2 := by
    have h2 := ((isLPOptimal_def _ _).mp hopt_min).2 x₀
      ((infRayLP_isLPFeasible_iff k x₀).mpr le_rfl)
    simpa [infRayLP, dotProduct, Fin.sum_univ_one, x₀] using h2
  exact ⟨rfl, hfin, le_antisymm hx_le hx_ge⟩

private lemma norm_toLp_le_sum_abs {d : ℕ} (x : Fin d → ℝ) :
    ‖toLp 2 x‖ ≤ ∑ i : Fin d, |x i| := by
  have hx : toLp 2 x = ∑ i : Fin d, toLp 2 (Pi.single i (x i)) := by
    rw [← toLp_sum]
    congr 1
    ext j
    simp
  rw [hx]
  refine (norm_sum_le Finset.univ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ j : Fin d, ‖(Pi.single i (x i) : Fin d → ℝ) j‖ ^ 2) = (x i) ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (mem_univ i) hi
  rw [hsum, Real.sqrt_sq_eq_abs]

private lemma norm_apply_le_toLp {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ ‖toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  simpa [Real.norm_eq_abs, sq_abs] using
    (single_le_sum (f := fun j : Fin d ↦ (x j) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))

private lemma norm_toLp_castVec {m n : ℕ} (h : m = n) (x : Fin n → ℝ) :
    ‖toLp 2 (castVec h x)‖ = ‖toLp 2 x‖ := by
  subst h; rfl

private lemma norm_toLp_append_le' {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    ‖toLp 2 (Fin.append u v)‖ ≤ ‖toLp 2 u‖ + ‖toLp 2 v‖ := by
  have h := EuclideanSpace.norm_sq_eq (toLp 2 (Fin.append u v))
  have hsum : ∑ i : Fin (a + b), ‖Fin.append u v i‖ ^ 2 =
      ∑ i : Fin a, ‖u i‖ ^ 2 + ∑ j : Fin b, ‖v j‖ ^ 2 := by
    rw [Fin.sum_univ_add]
    simp
  have ha : 0 ≤ ‖toLp 2 u‖ := norm_nonneg _
  have hb : 0 ≤ ‖toLp 2 v‖ := norm_nonneg _
  rw [← Real.sqrt_sq (add_nonneg ha hb), EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [hsum, ← EuclideanSpace.norm_sq_eq (toLp 2 u), ← EuclideanSpace.norm_sq_eq (toLp 2 v)]
  nlinarith

private lemma norm_toLp_finOne' (x : Fin 1 → ℝ) : ‖toLp 2 x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma exists_affine_norm_bound_affineLayer {dIn dOut : ℕ} (L : AffineLayer dIn dOut) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ x : Fin dIn → ℝ, ‖toLp 2 (L.eval x)‖ ≤ M * ‖toLp 2 x‖ + B := by
  let M : ℝ := ∑ i : Fin dOut, ∑ j : Fin dIn, |L.weight i j|
  let B : ℝ := ‖toLp 2 L.bias‖
  refine ⟨M, B, sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _, norm_nonneg _,
    fun x ↦ ?_⟩
  rw [AffineLayer.eval_def, toLp_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_toLp_le_sum_abs (L.weight *ᵥ x)).trans ?_
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (norm_apply_le_toLp x j) (abs_nonneg _)

private lemma exists_affine_norm_bound_annChain :
    ∀ {dIn dOut : ℕ} (c : ANNChain dIn dOut),
      ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
        ∀ x : Fin dIn → ℝ, ‖toLp 2 (c.realize relu x)‖ ≤ M * ‖toLp 2 x‖ + B
  | _, _, ANNChain.single L => by
    simpa [ANNChain.realize_single] using exists_affine_norm_bound_affineLayer L
  | _, _, ANNChain.cons head tail => by
    obtain ⟨M₁, B₁, hM₁, hB₁, hhead⟩ := exists_affine_norm_bound_affineLayer head
    obtain ⟨M₂, B₂, hM₂, hB₂, htail⟩ := exists_affine_norm_bound_annChain tail
    refine ⟨M₂ * M₁, M₂ * B₁ + B₂, mul_nonneg hM₂ hM₁, by positivity, fun x ↦ ?_⟩
    rw [ANNChain.realize_cons]
    have hact : ‖toLp 2 (multidimAct relu (head.eval x))‖ ≤ ‖toLp 2 (head.eval x)‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
      simp only [multidimAct_apply, Real.norm_eq_abs, sq_abs]
      rw [relu_def]
      rcases le_total (head.eval x i) 0 with hle | hle
      · rw [max_eq_right hle]; simp [sq_nonneg]
      · rw [max_eq_left hle]
    have h1 : ‖toLp 2 (head.eval x)‖ ≤ M₁ * ‖toLp 2 x‖ + B₁ := hhead x
    calc
      ‖toLp 2 (tail.realize relu (multidimAct relu (head.eval x)))‖
          ≤ M₂ * ‖toLp 2 (multidimAct relu (head.eval x))‖ + B₂ := htail _
      _ ≤ M₂ * (M₁ * ‖toLp 2 x‖ + B₁) + B₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (hact.trans h1) hM₂) le_rfl
      _ = (M₂ * M₁) * ‖toLp 2 x‖ + (M₂ * B₁ + B₂) := by ring

private lemma exists_affine_norm_bound_isReluMLP {dIn dOut : ℕ}
    {fn : (Fin dIn → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLP fn) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ x : Fin dIn → ℝ, ‖toLp 2 (fn x)‖ ≤ M * ‖toLp 2 x‖ + B := by
  rw [isReluMLP_def] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨M, B, hM, hB, hc⟩ := exists_affine_norm_bound_annChain c
  refine ⟨M, B, hM, hB, fun x ↦ ?_⟩
  rw [hΦ x, ANN.realizeAt_def, ANN.realize_mk, norm_toLp_castVec hout.symm]
  simpa [norm_toLp_castVec hin] using hc (castVec hin x)

private lemma exists_affine_norm_bound_isReluMLPTwo {d₁ d₂ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin dOut → ℝ)} (hfn : IsReluMLPTwo fn) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ x y, ‖toLp 2 (fn x y)‖ ≤ M * (‖toLp 2 x‖ + ‖toLp 2 y‖) + B := by
  rw [isReluMLPTwo_iff] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨M, B, hM, hB, hc⟩ := exists_affine_norm_bound_annChain c
  refine ⟨M, B, hM, hB, fun x y ↦ ?_⟩
  rw [hΦ x y, ANN.realizeAt_def, ANN.realize_mk, norm_toLp_castVec hout.symm]
  have h1 : ‖toLp 2 (c.realize relu (castVec hin (Fin.append x y)))‖ ≤
      M * ‖toLp 2 (Fin.append x y)‖ + B := by
    simpa [norm_toLp_castVec hin] using hc (castVec hin (Fin.append x y))
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (norm_toLp_append_le' x y) hM) le_rfl)

private lemma exists_affine_norm_bound_isReluMLPThree {d₁ d₂ d₃ dOut : ℕ}
    {fn : (Fin d₁ → ℝ) → (Fin d₂ → ℝ) → (Fin d₃ → ℝ) → (Fin dOut → ℝ)}
    (hfn : IsReluMLPThree fn) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ x y w, ‖toLp 2 (fn x y w)‖ ≤ M * (‖toLp 2 x‖ + ‖toLp 2 y‖ + ‖toLp 2 w‖) + B := by
  rw [isReluMLPThree_iff] at hfn
  obtain ⟨⟨m, n, c⟩, hin, hout, hΦ⟩ := hfn
  obtain ⟨M, B, hM, hB, hc⟩ := exists_affine_norm_bound_annChain c
  refine ⟨M, B, hM, hB, fun x y w ↦ ?_⟩
  rw [hΦ x y w, ANN.realizeAt_def, ANN.realize_mk, norm_toLp_castVec hout.symm]
  have h1 : ‖toLp 2 (c.realize relu (castVec hin (Fin.append x (Fin.append y w))))‖ ≤
      M * ‖toLp 2 (Fin.append x (Fin.append y w))‖ + B := by
    simpa [norm_toLp_castVec hin] using hc (castVec hin (Fin.append x (Fin.append y w)))
  have hnorm : ‖toLp 2 (Fin.append x (Fin.append y w))‖ ≤
      ‖toLp 2 x‖ + ‖toLp 2 y‖ + ‖toLp 2 w‖ := by
    linarith [norm_toLp_append_le' x (Fin.append y w), norm_toLp_append_le' y w]
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left hnorm hM) le_rfl)

private lemma infRayLP_mpnn_linear_bound {L : ℕ} {dV dW mV mW : ℕ → ℕ}
    (net : BipartiteMPNN L dV dW mV mW 1) (hmlp : net.IsMLP) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ k : ℕ, |net.eval (infRayLP k) 0 0| ≤ M * ((k : ℝ) + 1) + B := by
  rw [isMLP_def] at hmlp
  obtain ⟨hp0, hq0, hp, hq, hf, hg, hr⟩ := hmlp
  have hstates : ∀ l ≤ L, ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧
      ∀ k : ℕ, ‖toLp 2 ((net.layerStates (infRayLP k) l).1 0)‖ ≤ M * ((k : ℝ) + 1) + B ∧
        ‖toLp 2 ((net.layerStates (infRayLP k) l).2 0)‖ ≤ M * ((k : ℝ) + 1) + B := by
    intro l
    induction l with
    | zero =>
      intro _
      obtain ⟨Mp, Bp, hMp, hBp, hp_bd⟩ := exists_affine_norm_bound_isReluMLP hp0
      obtain ⟨Mq, Bq, hMq, hBq, hq_bd⟩ := exists_affine_norm_bound_isReluMLP hq0
      refine ⟨max Mp Mq, max Bp (Mq * 2 + Bq), le_max_of_le_left hMp, le_max_of_le_left hBp,
        fun k ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hcons : ‖toLp 2 (consFeatureVec (infRayLP k) 0)‖ ≤ (k : ℝ) + 1 := by
        rw [consFeatureVec_def, norm_toLp_finOne']
        have hb : (infRayLP k).b 0 = -((k : ℝ) + 1) := rfl
        rw [hb, abs_neg, abs_of_pos hk_pos]
      have hvar : ‖toLp 2 (varFeatureVec (infRayLP k) 0)‖ ≤ 2 := by
        refine (norm_toLp_le_sum_abs _).trans ?_
        rw [Fin.sum_univ_six, varFeatureVec_def,
          varFeatureEncode_apply_zero, varFeatureEncode_apply_one,
          varFeatureEncode_apply_two, varFeatureEncode_apply_three,
          varFeatureEncode_apply_four, varFeatureEncode_apply_five]
        have hc0 : (infRayLP k).c 0 = 1 := rfl
        have hl0 : (infRayLP k).l 0 = ((0 : ℝ) : WithBot ℝ) := rfl
        have hu0 : (infRayLP k).u 0 = (⊤ : WithTop ℝ) := rfl
        have hr0 : (infRayLP k).r = 0 := rfl
        rw [hc0, hl0, hu0, hr0]
        simp only [WithBot.recBotCoe_coe, WithTop.recTopCoe_top, id_eq, Nat.not_lt_zero]
        norm_num
      rw [layerStates_zero]
      constructor
      · refine (hp_bd _).trans (add_le_add (mul_le_mul (le_max_left Mp Mq) hcons
          (norm_nonneg _) (le_max_of_le_left hMp)) (le_max_left _ _))
      · have h1 := (hq_bd _).trans (add_le_add (mul_le_mul_of_nonneg_left hvar hMq) le_rfl)
        have h2 : Mq * 2 + Bq ≤ max Bp (Mq * 2 + Bq) := le_max_right _ _
        have h3 : 0 ≤ max Mp Mq * ((k : ℝ) + 1) :=
          mul_nonneg (le_max_of_le_left hMp) hk_pos.le
        linarith
    | succ l ih =>
      intro hl
      have hlt : l < L := hl
      obtain ⟨Ms, Bs, hMs, hBs, ihs⟩ := ih hlt.le
      obtain ⟨Mp, Bp, hMp, hBp, hp_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hp l hlt)
      obtain ⟨Mq, Bq, hMq, hBq, hq_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hq l hlt)
      obtain ⟨Mf, Bf, hMf, hBf, hf_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hf l hlt)
      obtain ⟨Mg, Bg, hMg, hBg, hg_bd⟩ := exists_affine_norm_bound_isReluMLPTwo (hg l hlt)
      let M₁ := max (Mp * (Ms + Mf * Ms)) (Mq * (Ms + Mg * Ms))
      let B₁ := max (Mp * (Bs + Mf * (Bs + 1) + Bf) + Bp)
        (Mq * (Bs + Mg * (Bs + 1) + Bg) + Bq)
      refine ⟨M₁, B₁, le_max_of_le_left (by positivity), le_max_of_le_left (by positivity),
        fun k ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hne : (infRayLP k).A 0 0 ≠ 0 := by
        simp only [infRayLP, Matrix.of_apply, Matrix.cons_val_fin_one,
          ne_eq, neg_eq_zero, one_div, inv_eq_zero]
        exact hk_pos.ne'
      have hA_le : |(infRayLP k).A 0 0| ≤ 1 := by
        simp only [infRayLP, Matrix.of_apply, Matrix.cons_val_fin_one,
          abs_neg, one_div, abs_inv]
        rw [abs_of_pos hk_pos]
        exact inv_le_one_of_one_le₀ (by linarith)
      have hvn : (infRayLP k).varNeighbors 0 = {0} := by
        ext j; fin_cases j; simp [hne]
      have hcn : (infRayLP k).consNeighbors 0 = {0} := by
        ext i; fin_cases i; simp [hne]
      obtain ⟨ihV, ihW⟩ := ihs k
      have hf_k : ‖toLp 2 (net.f l ((net.layerStates (infRayLP k) l).2 0)
          ((infRayLP k).A 0 0))‖ ≤ (Mf * Ms) * ((k : ℝ) + 1) + (Mf * (Bs + 1) + Bf) := by
        have h1 := hf_bd ((net.layerStates (infRayLP k) l).2 0) (fun _ ↦ (infRayLP k).A 0 0)
        rw [norm_toLp_finOne'] at h1
        have h2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).2 0)‖ + |(infRayLP k).A 0 0| ≤
            Ms * ((k : ℝ) + 1) + (Bs + 1) := by linarith
        calc
          ‖toLp 2 (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0))‖
              ≤ Mf * (Ms * ((k : ℝ) + 1) + (Bs + 1)) + Bf :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hMf) le_rfl)
          _ = (Mf * Ms) * ((k : ℝ) + 1) + (Mf * (Bs + 1) + Bf) := by ring
      have hg_k : ‖toLp 2 (net.g l ((net.layerStates (infRayLP k) l).1 0)
          ((infRayLP k).A 0 0))‖ ≤ (Mg * Ms) * ((k : ℝ) + 1) + (Mg * (Bs + 1) + Bg) := by
        have h1 := hg_bd ((net.layerStates (infRayLP k) l).1 0) (fun _ ↦ (infRayLP k).A 0 0)
        rw [norm_toLp_finOne'] at h1
        have h2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).1 0)‖ + |(infRayLP k).A 0 0| ≤
            Ms * ((k : ℝ) + 1) + (Bs + 1) := by linarith
        calc
          ‖toLp 2 (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0))‖
              ≤ Mg * (Ms * ((k : ℝ) + 1) + (Bs + 1)) + Bg :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 hMg) le_rfl)
          _ = (Mg * Ms) * ((k : ℝ) + 1) + (Mg * (Bs + 1) + Bg) := by ring
      rw [layerStates_succ]
      constructor
      · dsimp only
        rw [hvn, Finset.sum_singleton]
        have hp1 := hp_bd ((net.layerStates (infRayLP k) l).1 0)
          (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0))
        have hp2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).1 0)‖ +
            ‖toLp 2 (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0))‖ ≤
            (Ms + Mf * Ms) * ((k : ℝ) + 1) + (Bs + Mf * (Bs + 1) + Bf) := by linarith
        calc
          ‖toLp 2 (net.p l ((net.layerStates (infRayLP k) l).1 0)
              (net.f l ((net.layerStates (infRayLP k) l).2 0) ((infRayLP k).A 0 0)))‖
              ≤ Mp * ((Ms + Mf * Ms) * ((k : ℝ) + 1) + (Bs + Mf * (Bs + 1) + Bf)) + Bp :=
            hp1.trans (add_le_add (mul_le_mul_of_nonneg_left hp2 hMp) le_rfl)
          _ = (Mp * (Ms + Mf * Ms)) * ((k : ℝ) + 1) +
              (Mp * (Bs + Mf * (Bs + 1) + Bf) + Bp) := by ring
          _ ≤ M₁ * ((k : ℝ) + 1) + B₁ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hk_pos.le) (le_max_left _ _)
      · dsimp only
        rw [hcn, Finset.sum_singleton]
        have hq1 := hq_bd ((net.layerStates (infRayLP k) l).2 0)
          (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0))
        have hq2 : ‖toLp 2 ((net.layerStates (infRayLP k) l).2 0)‖ +
            ‖toLp 2 (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0))‖ ≤
            (Ms + Mg * Ms) * ((k : ℝ) + 1) + (Bs + Mg * (Bs + 1) + Bg) := by linarith
        calc
          ‖toLp 2 (net.q l ((net.layerStates (infRayLP k) l).2 0)
              (net.g l ((net.layerStates (infRayLP k) l).1 0) ((infRayLP k).A 0 0)))‖
              ≤ Mq * ((Ms + Mg * Ms) * ((k : ℝ) + 1) + (Bs + Mg * (Bs + 1) + Bg)) + Bq :=
            hq1.trans (add_le_add (mul_le_mul_of_nonneg_left hq2 hMq) le_rfl)
          _ = (Mq * (Ms + Mg * Ms)) * ((k : ℝ) + 1) +
              (Mq * (Bs + Mg * (Bs + 1) + Bg) + Bq) := by ring
          _ ≤ M₁ * ((k : ℝ) + 1) + B₁ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hk_pos.le)
              (le_max_right _ _)
  obtain ⟨Ms, Bs, hMs, hBs, hL⟩ := hstates L le_rfl
  obtain ⟨Mr, Br, hMr, hBr, hr_bd⟩ := exists_affine_norm_bound_isReluMLPThree hr
  refine ⟨3 * (Mr * Ms), 3 * (Mr * Bs) + Br, by positivity, by positivity, fun k ↦ ?_⟩
  obtain ⟨hV, hW⟩ := hL k
  have hev := hr_bd (∑ i : Fin 1, (net.layerStates (infRayLP k) L).1 i)
    (∑ j' : Fin 1, (net.layerStates (infRayLP k) L).2 j')
    ((net.layerStates (infRayLP k) L).2 0)
  rw [← eval_def, norm_toLp_finOne'] at hev
  simp only [Fin.sum_univ_one] at hev
  have hsum : ‖toLp 2 ((net.layerStates (infRayLP k) L).1 0)‖ +
      ‖toLp 2 ((net.layerStates (infRayLP k) L).2 0)‖ +
      ‖toLp 2 ((net.layerStates (infRayLP k) L).2 0)‖ ≤
      3 * (Ms * ((k : ℝ) + 1) + Bs) := by linarith
  calc
    |net.eval (infRayLP k) 0 0|
        ≤ Mr * (3 * (Ms * ((k : ℝ) + 1) + Bs)) + Br :=
      hev.trans (add_le_add (mul_le_mul_of_nonneg_left hsum hMr) le_rfl)
    _ = (3 * (Mr * Ms)) * ((k : ℝ) + 1) + (3 * (Mr * Bs) + Br) := by ring

/-- Necessity of `μ D < ∞` in Theorem 3 (`main.tex:365-374`): when `μ` is counting measure on an
infinite family of `1 × 1` LPs whose minimum-norm optimal solutions grow quadratically in `k` while
node features grow linearly, every ReLU `BipartiteMPNN` incurs error `> 1` on a set of infinite
measure. -/
theorem not_thm_sol_infinite_measure :
    ∃ (μ : MeasureTheory.Measure (StandardMILP 1 1)) (D : Set (StandardMILP 1 1)),
      MeasurableSet D ∧
      (∀ P ∈ D, P.r = 0 ∧ P.lpOptVal ≠ ⊤ ∧ P.lpOptVal ≠ ⊥) ∧
      ∀ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
        net.IsMLP →
          ¬ (μ {P ∈ D | 1 < Real.sqrt (∑ j : Fin 1, (net.eval P j 0 - minNormOptSol P j) ^ 2)} <
            ENNReal.ofReal 1) := by
  let μ : MeasureTheory.Measure (StandardMILP 1 1) := Measure.count
  let D : Set (StandardMILP 1 1) := Set.range infRayLP
  refine ⟨μ, D, (Set.countable_range infRayLP).measurableSet, ?_,
    fun L dV dW mV mW net hmlp hlt ↦ ?_⟩
  · rintro P ⟨k, rfl⟩
    exact ⟨(infRayLP_props k).1, (infRayLP_props k).2.1⟩
  · obtain ⟨M, B, hM, hB, hbd⟩ := infRayLP_mpnn_linear_bound net hmlp
    obtain ⟨K, hK⟩ := exists_nat_gt (M + B + 2)
    let E := {P ∈ D | 1 < Real.sqrt (∑ j : Fin 1, (net.eval P j 0 - minNormOptSol P j) ^ 2)}
    have hsub : infRayLP '' Set.Ici K ⊆ E := by
      rintro P ⟨k, hk, rfl⟩
      refine ⟨⟨k, rfl⟩, ?_⟩
      have hk1 : M + B + 2 < (k : ℝ) + 1 := by
        have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hev := hbd k
      have hsol := (infRayLP_props k).2.2
      have hdiff : 1 < |net.eval (infRayLP k) 0 0 - minNormOptSol (infRayLP k) 0| := by
        have hle_abs : net.eval (infRayLP k) 0 0 ≤ M * ((k : ℝ) + 1) + B :=
          (le_abs_self _).trans hev
        have hM_le : M * ((k : ℝ) + 1) ≤ (M + B + 2) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hk_pos.le
        have hB_le : B ≤ B * ((k : ℝ) + 1) := le_mul_of_one_le_right hB (by linarith)
        have hquad : M * ((k : ℝ) + 1) + B + 1 < ((k : ℝ) + 1) ^ 2 := by
          nlinarith
        rw [hsol]
        exact lt_abs.mpr (Or.inr (by linarith))
      simpa only [Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using hdiff
    have hinf : E.Infinite :=
      ((Set.Ici_infinite K).image infRayLP_injective.injOn).mono hsub
    have htop : μ E = ⊤ := Measure.count_apply_infinite hinf
    rw [htop] at hlt
    exact (not_top_lt hlt).elim

/-- Concrete `2 × 2` LP instance witnessing joint non-vacuity of Theorems 2 and 3. -/
noncomputable def nonvacuityLP : StandardMILP 2 2 where
  c := ![1, 1]
  A := Matrix.of ![![-2, -1], ![-1, -2]]
  b := ![-3 / 2, -3 / 2]
  l := fun _ ↦ ((0 : ℝ) : WithBot ℝ)
  u := fun _ ↦ ((2 : ℝ) : WithTop ℝ)
  r := 0
  hr := Nat.zero_le 2

private lemma nonvacuityLP_isLPFeasible_iff (x : Fin 2 → ℝ) :
    nonvacuityLP.IsLPFeasible x ↔
      3 / 2 ≤ 2 * x 0 + x 1 ∧ 3 / 2 ≤ x 0 + 2 * x 1 ∧
        0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by
  rw [isLPFeasible_iff]
  simp only [nonvacuityLP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.le_def,
    Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    WithBot.coe_le_coe, WithTop.coe_le_coe]
  exact ⟨fun ⟨⟨hA0, hA1⟩, h0, h1⟩ ↦ ⟨by linarith, by linarith, h0.1, h0.2, h1.1, h1.2⟩,
    fun ⟨hc0, hc1, h0l, h0u, h1l, h1u⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩⟩

private lemma nonvacuityLP_dot (x : Fin 2 → ℝ) : nonvacuityLP.c ⬝ᵥ x = x 0 + x 1 := by
  simp [nonvacuityLP, dotProduct, Fin.sum_univ_two]

private lemma nonvacuityLP_props :
    nonvacuityLP.r = 0 ∧
      nonvacuityLP.lpOptVal = ((1 : ℝ) : EReal) ∧
      minNormOptSol nonvacuityLP = ![1 / 2, 1 / 2] := by
  have hopt : nonvacuityLP.IsLPOptimal ![1 / 2, 1 / 2] := by
    rw [isLPOptimal_def]
    refine ⟨(nonvacuityLP_isLPFeasible_iff _).mpr (by norm_num), fun x' hx' ↦ ?_⟩
    obtain ⟨hc0, hc1, _⟩ := (nonvacuityLP_isLPFeasible_iff x').mp hx'
    rw [nonvacuityLP_dot, nonvacuityLP_dot]
    norm_num
    linarith
  have hval : nonvacuityLP.lpOptVal = ((1 : ℝ) : EReal) := by
    have hv := lpOptVal_eq_coe_of_isLPOptimal hopt
    rwa [nonvacuityLP_dot, show (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 +
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = 1 by norm_num] at hv
  have hfin : nonvacuityLP.lpOptVal ≠ ⊤ ∧ nonvacuityLP.lpOptVal ≠ ⊥ := by
    rw [hval]
    exact ⟨EReal.coe_ne_top 1, EReal.coe_ne_bot 1⟩
  have hsol : minNormOptSol nonvacuityLP = ![1 / 2, 1 / 2] := by
    have hm := minNormOptSol_isLPOptimal hfin
    rw [isLPOptimal_def] at hm
    obtain ⟨hc0, hc1, _⟩ := (nonvacuityLP_isLPFeasible_iff _).mp hm.1
    have hle := hm.2 ![1 / 2, 1 / 2] ((nonvacuityLP_isLPFeasible_iff _).mpr (by norm_num))
    rw [nonvacuityLP_dot, nonvacuityLP_dot] at hle
    norm_num at hle
    ext j
    fin_cases j <;> simp <;> linarith
  exact ⟨rfl, hval, hsol⟩

/-- Joint non-vacuity witness for `thm_obj`, `thm_sol_finite`, and `thm_sol_measurable` on a
nontrivial `2 × 2` LP with unique fractional canonical solution `(1 / 2, 1 / 2)`. -/
theorem thm_obj_and_sol_nonvacuity_witness :
    nonvacuityLP.r = 0 ∧
      nonvacuityLP.lpOptVal = ((1 : ℝ) : EReal) ∧
      minNormOptSol nonvacuityLP = ![1 / 2, 1 / 2] ∧
      (∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
        net.IsMLP ∧ |(∑ j : Fin 2, net.eval nonvacuityLP j 0) - 1| < 1 / 8) ∧
      (∃ (L : ℕ) (net : BipartiteMPNN L (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1),
        net.IsMLP ∧
          Real.sqrt (∑ j : Fin 2, (net.eval nonvacuityLP j 0 - minNormOptSol nonvacuityLP j) ^ 2) <
            1 / 8) ∧
      (∃ (L : ℕ) (dV dW mV mW : ℕ → ℕ) (net : BipartiteMPNN L dV dW mV mW 1),
        net.IsMLP ∧
          Measure.dirac (⟨(2, 2), nonvacuityLP⟩ : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2)
            {x ∈ ({⟨(2, 2), nonvacuityLP⟩} : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2)) |
              1 / 8 < Real.sqrt (∑ j : Fin x.1.2, (net.eval x.2 j 0 - minNormOptSol x.2 j) ^ 2)} <
            ENNReal.ofReal (1 / 8)) := by
  obtain ⟨hr, hval, hsol⟩ := nonvacuityLP_props
  have hfin : nonvacuityLP.r = 0 ∧ nonvacuityLP.lpOptVal ≠ ⊤ ∧ nonvacuityLP.lpOptVal ≠ ⊥ := by
    rw [hval]
    exact ⟨hr, EReal.coe_ne_top 1, EReal.coe_ne_bot 1⟩
  let Dfin : Finset (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := {⟨(2, 2), nonvacuityLP⟩}
  have hDfin : ∀ x ∈ Dfin, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥ := by
    intro x hx
    simp only [Dfin, Finset.mem_singleton] at hx
    subst hx
    exact hfin
  obtain ⟨L₁, net₁, hmlp₁, hobj⟩ := thm_obj Dfin hDfin (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨L₂, net₂, hmlp₂, hsolf⟩ := thm_sol_finite Dfin hDfin (by norm_num : (0 : ℝ) < 1 / 8)
  let x₀ : Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2 := ⟨(2, 2), nonvacuityLP⟩
  let Dset : Set (Σ mn : ℕ × ℕ, StandardMILP mn.1 mn.2) := {x₀}
  have hDmeas : MeasurableSet Dset := MeasurableSpace.measurableSet_iInf.mpr fun mn ↦ by
    change MeasurableSet (Sigma.mk mn ⁻¹' Dset)
    by_cases h : mn = (2, 2)
    · subst h
      have heq : Sigma.mk (2, 2) ⁻¹' Dset = {nonvacuityLP} := by
        ext P; simp [Dset, x₀]
      rw [heq]
      exact measurableSet_singleton _
    · have heq : Sigma.mk mn ⁻¹' Dset = ∅ := by
        ext P; simp [Dset, x₀, h]
      rw [heq]
      exact MeasurableSet.empty
  have hDlt : Measure.dirac x₀ Dset < ⊤ := by simp [Dset]
  have hDlp : ∀ x ∈ Dset, x.2.r = 0 ∧ x.2.lpOptVal ≠ ⊤ ∧ x.2.lpOptVal ≠ ⊥ := by
    rintro x rfl
    exact hfin
  obtain ⟨L₃, dV, dW, mV, mW, net₃, hmlp₃, hsolm⟩ :=
    thm_sol_measurable (Measure.dirac x₀) Dset hDmeas hDlt hDlp
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (0 : ℝ) < 1 / 8)
  have hobj' := hobj ⟨(2, 2), nonvacuityLP⟩ (Finset.mem_singleton.mpr rfl)
  rw [hval, EReal.toReal_coe] at hobj'
  exact ⟨hr, hval, hsol, ⟨L₁, net₁, hmlp₁, hobj'⟩,
    ⟨L₂, net₂, hmlp₂, hsolf ⟨(2, 2), nonvacuityLP⟩ (Finset.mem_singleton.mpr rfl)⟩,
    ⟨L₃, dV, dW, mV, mW, net₃, hmlp₃, hsolm⟩⟩

end Papers.arxiv_2512_09355
