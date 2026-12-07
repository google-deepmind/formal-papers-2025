module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.GaussHypergeom

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Real Gauss Summation at Unit Argument for General Non-Pole Parameters

Supporting real-valued lemmas for `Papers.arxiv_2507_19501.GaussHypergeomIntegral`:
* `Papers.arxiv_2507_19501.gauss_ratio_rpow_le`: one-step ratio-monotonicity bound for
  `{}_2F_1(a₁, a₂; b₁; 1)` terms and telescoping remainders.
* `Papers.arxiv_2507_19501.real_hasSum_gaussHypergeom_one`: classical Gauss summation theorem at
  `x = 1` for arbitrary real `a, b, c` with `a + b < c` and `c ∉ -ℕ`, proved by contiguous
  telescoping from `Real.hasSum_gaussHypergeom_one`.
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt Filter Polynomial
open scoped DualNumber Nat Topology

lemma ascPochhammer_eval_eq_prod (k : ℕ) (w : ℝ) :
    (ascPochhammer ℝ k).eval w = ∏ r ∈ Finset.range k, (w + (r : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma ascPochhammer_eval_succ_left (k : ℕ) (w : ℝ) :
    (ascPochhammer ℝ (k + 1)).eval w = w * (ascPochhammer ℝ k).eval (w + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval]
    push_cast
    ring

private lemma ascPochhammer_eval_ne_zero_of_forall {c : ℝ} (hc : ∀ j : ℕ, c ≠ -(j : ℝ))
    (k : ℕ) : (ascPochhammer ℝ k).eval c ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih fun h ↦ hc k (by linarith)

/-- One-step ratio comparison `((m + 1) / m)^p ≤ ((u₃ + m)(m + 1)) / ((u₁ + m)(u₂ + m))`
for large `m`. -/
lemma gauss_ratio_rpow_le {p gap W₁ W₂ W₃ u₁ u₂ u₃ : ℝ} {m : ℕ}
    (hp : 0 < p) (hm : 1 ≤ m)
    (hu1 : |u₁| ≤ W₁) (hu2 : |u₂| ≤ W₂) (hu3 : |u₃| ≤ W₃)
    (hpos1 : 0 < u₁ + m) (hpos2 : 0 < u₂ + m) (hpos3 : 0 < u₃ + m)
    (hdiff : p + gap ≤ u₃ + 1 - u₁ - u₂)
    (hm_ge : W₁ * W₂ + W₃ + p * (W₃ + 1) + p * W₃ ≤ gap * (m : ℝ)) :
    (((m + 1 : ℕ) : ℝ) ^ p / (m : ℝ) ^ p) ≤
      ((u₃ + m) * (m + 1)) / ((u₁ + m) * (u₂ + m)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hW1 : 0 ≤ W₁ := (abs_nonneg _).trans hu1
  have hW3 : 0 ≤ W₃ := (abs_nonneg _).trans hu3
  have hlog1 := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / (m : ℝ) by positivity)
  have hlog2 := Real.one_sub_inv_le_log_of_pos
    (show 0 < ((u₃ + m) * (m + 1)) / ((u₁ + m) * (u₂ + m)) by positivity)
  rw [inv_div] at hlog2
  have hu12 : u₁ * u₂ ≤ W₁ * W₂ :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul hu1 hu2 (abs_nonneg _) hW1))
  have hu3_le : u₃ ≤ W₃ := (le_abs_self _).trans hu3
  have hu3_ge : -W₃ ≤ u₃ := by linarith [neg_abs_le u₃, hu3]
  have h3m : u₃ ≤ W₃ * (m : ℝ) := hu3_le.trans (le_mul_of_one_le_right hW3 hm1)
  have h31m : (u₃ + 1) * (m : ℝ) ≤ (W₃ + 1) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hm_pos.le
  have h_inner : (u₃ + m) * (m + 1) ≤ (m : ℝ) * (m : ℝ) + (W₃ + 1) * (m : ℝ) + W₃ * (m : ℝ) := by
    linarith only [show (u₃ + m) * (m + 1) = (m : ℝ) * (m : ℝ) + (u₃ + 1) * (m : ℝ) + u₃ by ring,
      h3m, h31m]
  have h_lhs : p * ((u₃ + m) * (m + 1)) ≤
      p * ((m : ℝ) * (m : ℝ)) + (p * (W₃ + 1) + p * W₃) * (m : ℝ) :=
    (mul_le_mul_of_nonneg_left h_inner hp.le).trans_eq (by ring)
  have hq0 := mul_le_mul_of_nonneg_right hm_ge hm_pos.le
  have hq := mul_le_mul_of_nonneg_right hdiff (mul_nonneg hm_pos.le hm_pos.le)
  have hw := mul_le_mul_of_nonneg_right
    (by linarith only [hu12, hu3_ge] : -W₃ - W₁ * W₂ ≤ u₃ - u₁ * u₂) hm_pos.le
  have hpoly : p * ((u₃ + m) * (m + 1)) ≤
      (m : ℝ) * ((u₃ + m) * (m + 1) - (u₁ + m) * (u₂ + m)) := by
    rw [show (m : ℝ) * ((u₃ + m) * (m + 1) - (u₁ + m) * (u₂ + m)) =
      (u₃ + 1 - u₁ - u₂) * ((m : ℝ) * (m : ℝ)) + (u₃ - u₁ * u₂) * (m : ℝ) by ring]
    linarith only [h_lhs, hq0, hq, hw,
      show (p + gap) * ((m : ℝ) * (m : ℝ)) =
        p * ((m : ℝ) * (m : ℝ)) + gap * (m : ℝ) * (m : ℝ) by ring,
      show (W₁ * W₂ + W₃ + p * (W₃ + 1) + p * W₃) * (m : ℝ) =
        (p * (W₃ + 1) + p * W₃) * (m : ℝ) + (W₁ * W₂ + W₃) * (m : ℝ) by ring]
  rw [Nat.cast_add_one, ← Real.div_rpow (by positivity) hm_pos.le,
    Real.rpow_def_of_pos (by positivity)]
  refine (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hlog1 hp.le).trans ?_)).trans
    (Real.exp_log (by positivity)).le
  have hdiv : p / (m : ℝ) ≤ 1 - ((u₁ + m) * (u₂ + m)) / ((u₃ + m) * (m + 1)) := by
    rw [le_sub_iff_add_le, div_add_div _ _ hm_pos.ne' (by positivity), div_le_one (by positivity)]
    linarith only [hpoly]
  linarith only [hdiv, hlog2,
    show (((m : ℝ) + 1) / (m : ℝ) - 1) * p = p / (m : ℝ) by field_simp; ring]

private noncomputable def gaussOneTele (a b c : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => -((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ m).eval (b + 1)) /
      ((ascPochhammer ℝ (m + 1)).eval c * (m ! : ℝ))

private lemma gaussOneTele_sub (a b c : ℝ) (hc : ∀ j : ℕ, c ≠ -(j : ℝ)) (m : ℕ) :
    ((c - a) / c) * realHypergeomCoeff ![a, b + 1] ![c + 1] m -
      realHypergeomCoeff ![a, b] ![c] m =
      gaussOneTele a b c (m + 1) - gaussOneTele a b c m := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  cases m with
  | zero =>
    simp only [gaussOneTele, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      ascPochhammer_zero, ascPochhammer_succ_eval, eval_one,
      Nat.cast_zero, add_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    field_simp [hc0]; ring
  | succ n =>
    have hpc : (ascPochhammer ℝ (n + 1)).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_forall hc _
    have hc_n1 : c + ((n : ℝ) + 1) ≠ 0 := fun h ↦ hc (n + 1) (by push_cast; linarith)
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h_c1 : (ascPochhammer ℝ (n + 1)).eval (c + 1) =
        (ascPochhammer ℝ (n + 1)).eval c * (c + ((n : ℝ) + 1)) / c := by
      have h1 := ascPochhammer_eval_succ_left (n + 1) c
      rw [ascPochhammer_succ_eval] at h1
      push_cast at h1 ⊢
      field_simp [hc0]
      linarith
    simp only [gaussOneTele, realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [h_c1, ascPochhammer_succ_eval (S := ℝ) (n + 1) a,
      ascPochhammer_succ_eval (S := ℝ) n (b + 1), ascPochhammer_eval_succ_left n b,
      ascPochhammer_succ_eval (S := ℝ) (n + 1) c, Nat.factorial_succ]
    push_cast
    field_simp [hc0, hpc, hc_n1, hfac, hn1]
    ring

private lemma tendsto_gaussOneTele {a b c : ℝ} (hc : ∀ j : ℕ, c ≠ -(j : ℝ)) (habc : a + b < c) :
    Tendsto (gaussOneTele a b c) atTop (𝓝 0) := by
  let ε₀ : ℝ := (c - a - b) / 2
  have hε₀ : 0 < ε₀ := by dsimp only [ε₀]; linarith
  let u₁ : ℝ := a + 1; let u₂ : ℝ := b + 1; let u₃ : ℝ := c + 1
  let W₁ : ℝ := |u₁|; let W₂ : ℝ := |u₂|; let W₃ : ℝ := |u₃|
  let M₀ : ℕ := Nat.ceil (max (W₁ + W₂ + W₃ + 2)
    ((W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2)) + 1
  have hM0_pos : 1 ≤ M₀ := by dsimp only [M₀]; omega
  have hmono : ∀ m ≥ M₀, |gaussOneTele a b c (m + 1)| * ((m + 1 : ℕ) : ℝ) ^ ε₀ ≤
      |gaussOneTele a b c (M₀ + 1)| * ((M₀ + 1 : ℕ) : ℝ) ^ ε₀ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine le_trans ?_ ih
      have hm1 : 1 ≤ m := hM0_pos.trans hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hM_ge1 : W₁ + W₂ + W₃ + 2 ≤ (m : ℝ) :=
        calc W₁ + W₂ + W₃ + 2
            ≤ max (W₁ + W₂ + W₃ + 2)
                ((W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2) := le_max_left _ _
          _ ≤ (Nat.ceil (max (W₁ + W₂ + W₃ + 2)
                ((W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2)) : ℝ) := Nat.le_ceil _
          _ ≤ (m : ℝ) := Nat.cast_le.mpr (by dsimp only [M₀] at hm; omega)
      have hM_ge2 : (W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2 ≤ (m : ℝ) :=
        calc (W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2
            ≤ max (W₁ + W₂ + W₃ + 2)
                ((W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2) := le_max_right _ _
          _ ≤ (Nat.ceil (max (W₁ + W₂ + W₃ + 2)
                ((W₁ * W₂ + W₃ + ε₀ * (W₃ + 1) + ε₀ * W₃) / ε₀ + 2)) : ℝ) := Nat.le_ceil _
          _ ≤ (m : ℝ) := Nat.cast_le.mpr (by dsimp only [M₀] at hm; omega)
      have hpos1 : 0 < u₁ + m := by linarith [neg_abs_le u₁, abs_nonneg u₂, abs_nonneg u₃]
      have hpos2 : 0 < u₂ + m := by linarith [neg_abs_le u₂, abs_nonneg u₁, abs_nonneg u₃]
      have hpos3 : 0 < u₃ + m := by linarith [neg_abs_le u₃, abs_nonneg u₁, abs_nonneg u₂]
      have hratio_pow : (((m + 2 : ℕ) : ℝ) ^ ε₀ / ((m + 1 : ℕ) : ℝ) ^ ε₀) ≤
          ((u₃ + m) * (m + 1)) / ((u₁ + m) * (u₂ + m)) := by
        have hstep := gauss_ratio_rpow_le (gap := ε₀) hε₀ hm1 le_rfl le_rfl le_rfl
          hpos1 hpos2 hpos3 (by dsimp only [ε₀, u₁, u₂, u₃]; linarith)
          (by rw [mul_comm ε₀ (m : ℝ)]; dsimp only [W₁, W₂, W₃] at hM_ge2
              exact (div_le_iff₀ hε₀).mp (by linarith))
        have hbase : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
          push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hm_pos]
        have hrpow_mono : ((m + 2 : ℕ) : ℝ) ^ ε₀ / ((m + 1 : ℕ) : ℝ) ^ ε₀ ≤
            ((m + 1 : ℕ) : ℝ) ^ ε₀ / (m : ℝ) ^ ε₀ := by
          rw [← Real.div_rpow (by positivity) (by positivity),
            ← Real.div_rpow (by positivity) hm_pos.le]
          exact Real.rpow_le_rpow (by positivity) hbase hε₀.le
        exact hrpow_mono.trans hstep
      have hrec : |gaussOneTele a b c (m + 2)| = |gaussOneTele a b c (m + 1)| *
          (((u₁ + m) * (u₂ + m)) / ((u₃ + m) * (m + 1))) := by
        rw [show gaussOneTele a b c (m + 2) =
            -((ascPochhammer ℝ (m + 2)).eval a * (ascPochhammer ℝ (m + 1)).eval (b + 1)) /
              ((ascPochhammer ℝ (m + 2)).eval c * ((m + 1)! : ℝ)) from rfl,
          show gaussOneTele a b c (m + 1) =
            -((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ m).eval (b + 1)) /
              ((ascPochhammer ℝ (m + 1)).eval c * (m ! : ℝ)) from rfl,
          ascPochhammer_succ_eval (S := ℝ) (m + 1) a,
          ascPochhammer_succ_eval (S := ℝ) m (b + 1),
          ascPochhammer_succ_eval (S := ℝ) (m + 1) c,
          Nat.factorial_succ]
        have hpc : (ascPochhammer ℝ (m + 1)).eval c ≠ 0 :=
          ascPochhammer_eval_ne_zero_of_forall hc _
        have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
        have heq : -((ascPochhammer ℝ (m + 1)).eval a * (a + ((m + 1 : ℕ) : ℝ)) *
              ((ascPochhammer ℝ m).eval (b + 1) * (b + 1 + (m : ℝ)))) /
              ((ascPochhammer ℝ (m + 1)).eval c * (c + ((m + 1 : ℕ) : ℝ)) *
                (((m + 1 : ℕ) * m ! : ℕ) : ℝ)) =
            (-((ascPochhammer ℝ (m + 1)).eval a * (ascPochhammer ℝ m).eval (b + 1)) /
              ((ascPochhammer ℝ (m + 1)).eval c * (m ! : ℝ))) *
            (((u₁ + m) * (u₂ + m)) / ((u₃ + m) * ((m : ℝ) + 1))) := by
          dsimp only [u₁, u₂, u₃]; push_cast; field_simp [hpc, hfac, hpos3.ne']; ring
        rw [heq, abs_mul, abs_of_pos (show 0 < ((u₁ + m) * (u₂ + m)) /
          ((u₃ + m) * ((m : ℝ) + 1)) by positivity)]
      calc |gaussOneTele a b c (m + 2)| * ((m + 2 : ℕ) : ℝ) ^ ε₀
          = (|gaussOneTele a b c (m + 1)| *
              ((((u₁ + m) * (u₂ + m)) / ((u₃ + m) * (m + 1))) *
                (((m + 2 : ℕ) : ℝ) ^ ε₀ / ((m + 1 : ℕ) : ℝ) ^ ε₀))) *
              ((m + 1 : ℕ) : ℝ) ^ ε₀ := by
            rw [hrec]
            field_simp
              [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℕ)) ε₀).ne']
        _ ≤ |gaussOneTele a b c (m + 1)| * ((m + 1 : ℕ) : ℝ) ^ ε₀ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            refine mul_le_of_le_one_right (abs_nonneg _) ?_
            exact (mul_le_mul_of_nonneg_left hratio_pow (by positivity)).trans_eq
              (by field_simp [hpos1.ne', hpos2.ne', hpos3.ne'])
  let C : ℝ := |gaussOneTele a b c (M₀ + 1)| * ((M₀ + 1 : ℕ) : ℝ) ^ ε₀
  have hlim : Tendsto (fun m : ℕ ↦ C * (m : ℝ) ^ (-ε₀)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_rpow_neg_atTop hε₀).comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (M₀ + 1)] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Real.norm_eq_abs, show m + (M₀ + 1) = (m + M₀) + 1 by omega]
  have hm_ge : M₀ ≤ m + M₀ := Nat.le_add_left M₀ m
  have hpos : (0 : ℝ) < ((m + M₀ + 1 : ℕ) : ℝ) := by positivity
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hpos ε₀)]
  exact hmono (m + M₀) hm_ge

private lemma ascPochhammer_eval_inl (r : ℝ) (k : ℕ) :
    (ascPochhammer (DualNumber ℝ) k).eval (inl r) = inl ((ascPochhammer ℝ k).eval r) := by
  induction k with
  | zero => simp [inl_one]
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
    ext <;> simp

private lemma real_summable_gaussHypergeom_one (a b c : ℝ)
    (hc : ∀ j : ℕ, c ≠ -(j : ℝ)) (habc : a + b < c) :
    Summable (realHypergeomCoeff ![a, b] ![c]) := by
  have hconv := dualGauss_absConv_unit_circle_of_snd_eq_zero (inl a) (inl b) (inl c)
    (fun m ↦ by simpa using hc m) (x := (1 : DualNumber ℝ)) (by simp [dualAbs_def]) rfl
    (by simpa using habc)
  refine hconv.1.of_norm.congr fun k ↦ ?_
  have h1 : (1 : DualNumber ℝ) ^ k = 1 := one_pow k
  simp only [h1, mul_one, dualHypergeomCoeff_def, realHypergeomCoeff_def, Fin.prod_univ_two,
    Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ascPochhammer_eval_inl, ← inl_mul]
  simp [div_eq_mul_inv]

private lemma real_tsum_gaussHypergeom_one_shift_right (a b c : ℝ)
    (hc : ∀ j : ℕ, c ≠ -(j : ℝ)) (habc : a + b < c) :
    ∑' m : ℕ, realHypergeomCoeff ![a, b] ![c] m =
      ((c - a) / c) * ∑' m : ℕ, realHypergeomCoeff ![a, b + 1] ![c + 1] m := by
  have hc1 : ∀ j : ℕ, c + 1 ≠ -(j : ℝ) := fun j h ↦ hc (j + 1) (by push_cast; linarith)
  have hs0 := real_summable_gaussHypergeom_one a b c hc habc
  have hs1 := real_summable_gaussHypergeom_one a (b + 1) (c + 1) hc1 (by linarith)
  have hpart0 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, realHypergeomCoeff ![a, b] ![c] m)
      atTop (𝓝 (∑' m : ℕ, realHypergeomCoeff ![a, b] ![c] m)) := hs0.hasSum.tendsto_sum_nat
  have hpart1 : Tendsto (fun N : ℕ ↦
      ((c - a) / c) * ∑ m ∈ Finset.range N, realHypergeomCoeff ![a, b + 1] ![c + 1] m)
      atTop (𝓝 (((c - a) / c) * ∑' m : ℕ, realHypergeomCoeff ![a, b + 1] ![c + 1] m)) :=
    tendsto_const_nhds.mul hs1.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun N : ℕ ↦
      ((c - a) / c) * ∑ m ∈ Finset.range N, realHypergeomCoeff ![a, b + 1] ![c + 1] m -
        ∑ m ∈ Finset.range N, realHypergeomCoeff ![a, b] ![c] m) atTop (𝓝 0) := by
    refine (tendsto_gaussOneTele hc habc).congr fun N ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact ((Finset.sum_congr rfl fun m _ ↦ gaussOneTele_sub a b c hc m).trans
      (by rw [Finset.sum_range_sub (gaussOneTele a b c) N, gaussOneTele, sub_zero])).symm
  have hlim0 := hpart1.sub hdiff
  simp only [sub_sub_cancel, sub_zero] at hlim0
  exact tendsto_nhds_unique hpart0 hlim0

private lemma real_hasSum_gaussHypergeom_one_of_pos_left {a : ℝ} (ha : 0 < a) (b c : ℝ)
    (hc : ∀ j : ℕ, c ≠ -(j : ℝ)) (habc : a + b < c) :
    HasSum (realHypergeomCoeff ![a, b] ![c])
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have hgen : ∀ n : ℕ, ∀ b c : ℝ, 0 < b + n → (∀ j : ℕ, c ≠ -(j : ℝ)) → a + b < c →
      HasSum (realHypergeomCoeff ![a, b] ![c])
        (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
    intro n; induction n with
    | zero =>
      intro b c hb hc habc
      rw [Nat.cast_zero, add_zero] at hb
      have hc_pos : 0 < c := by linarith
      have hsum := (Real.hasSum_gaussHypergeom_one ha hb habc).mul_left
        (Real.Gamma c / (Real.Gamma a * Real.Gamma b))
      have hGa := (Real.Gamma_pos_of_pos ha).ne'
      have hGb := (Real.Gamma_pos_of_pos hb).ne'
      have hGc := (Real.Gamma_pos_of_pos hc_pos).ne'
      have hGca := (Real.Gamma_pos_of_pos (show 0 < c - a by linarith)).ne'
      have hGcb := (Real.Gamma_pos_of_pos (show 0 < c - b by linarith)).ne'
      convert hsum.congr_fun fun k ↦ ?_ using 1
      · field_simp [hGa, hGb, hGca, hGcb]
      · simp only [realHypergeomCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          ascPochhammer_eval_eq_prod]
        rw [← Real.Gamma_add_nat_div ha k, ← Real.Gamma_add_nat_div hb k,
          ← Real.Gamma_add_nat_div hc_pos k]
        field_simp [hGa, hGb, hGc,
          (Real.Gamma_pos_of_pos (show 0 < c + k by positivity)).ne',
          (Nat.cast_pos (α := ℝ).mpr k.factorial_pos).ne']
    | succ n ih =>
      intro b c hbn hc habc
      have hc1 : ∀ j : ℕ, c + 1 ≠ -(j : ℝ) := fun j h ↦ hc (j + 1) (by push_cast; linarith)
      push_cast at hbn
      have hih := ih (b + 1) (c + 1) (by linarith) hc1 (by linarith)
      have htsum : ∑' m : ℕ, realHypergeomCoeff ![a, b] ![c] m =
          Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
        rw [real_tsum_gaussHypergeom_one_shift_right a b c hc habc, hih.tsum_eq]
        have hc0 : c ≠ 0 := by simpa using hc 0
        rw [show (c + 1) - a - (b + 1) = c - a - b by ring,
          show (c + 1) - (b + 1) = c - b by ring, Real.Gamma_add_one hc0]
        by_cases hca : c - a = 0
        · simp [hca]
        · rw [show (c + 1) - a = (c - a) + 1 by ring, Real.Gamma_add_one hca]
          field_simp [hc0, hca]
      rw [← htsum]
      exact (real_summable_gaussHypergeom_one a b c hc habc).hasSum
  exact hgen (Nat.ceil (max (1 - b) 0)) b c
    (by linarith [le_max_left (1 - b) 0, Nat.le_ceil (max (1 - b) 0)]) hc habc

private lemma realHypergeomCoeff_comm (a b c : ℝ) (m : ℕ) :
    realHypergeomCoeff ![a, b] ![c] m = realHypergeomCoeff ![b, a] ![c] m := by
  simp only [realHypergeomCoeff_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Classical Gauss summation theorem at `x = 1` for arbitrary real parameters `a, b, c` with
`c ∉ -ℕ` and `a + b < c`. -/
lemma real_hasSum_gaussHypergeom_one (a b c : ℝ)
    (hc : ∀ j : ℕ, c ≠ -(j : ℝ)) (habc : a + b < c) :
    HasSum (realHypergeomCoeff ![a, b] ![c])
      (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
  have hgen : ∀ n : ℕ, ∀ a c : ℝ, 0 < a + n → (∀ j : ℕ, c ≠ -(j : ℝ)) → a + b < c →
      HasSum (realHypergeomCoeff ![a, b] ![c])
        (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b))) := by
    intro n; induction n with
    | zero =>
      intro a c ha hc habc
      rw [Nat.cast_zero, add_zero] at ha
      exact real_hasSum_gaussHypergeom_one_of_pos_left ha b c hc habc
    | succ n ih =>
      intro a c han hc habc
      have hc1 : ∀ j : ℕ, c + 1 ≠ -(j : ℝ) := fun j h ↦ hc (j + 1) (by push_cast; linarith)
      push_cast at han
      have hih := ih (a + 1) (c + 1) (by linarith) hc1 (by linarith)
      have hshift : ∑' m : ℕ, realHypergeomCoeff ![a, b] ![c] m =
          ((c - b) / c) * ∑' m : ℕ, realHypergeomCoeff ![a + 1, b] ![c + 1] m := by
        simp_rw [realHypergeomCoeff_comm a b c, realHypergeomCoeff_comm (a + 1) b (c + 1)]
        exact real_tsum_gaussHypergeom_one_shift_right b a c hc (by linarith)
      have htsum : ∑' m : ℕ, realHypergeomCoeff ![a, b] ![c] m =
          Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
        rw [hshift, hih.tsum_eq]
        have hc0 : c ≠ 0 := by simpa using hc 0
        rw [show (c + 1) - (a + 1) - b = c - a - b by ring,
          show (c + 1) - (a + 1) = c - a by ring, Real.Gamma_add_one hc0]
        by_cases hcb : c - b = 0
        · simp [hcb]
        · rw [show (c + 1) - b = (c - b) + 1 by ring, Real.Gamma_add_one hcb]
          field_simp [hc0, hcb]
      rw [← htsum]
      exact (real_summable_gaussHypergeom_one a b c hc habc).hasSum
  exact hgen (Nat.ceil (max (1 - a) 0)) a c
    (by linarith [le_max_left (1 - a) 0, Nat.le_ceil (max (1 - a) 0)]) hc habc

private lemma nat_add_factorial_le_factorial_mul_pow (A k : ℕ) :
    (((A + k)! : ℕ) : ℝ) ≤ (k ! : ℝ) * ((A + k : ℝ) ^ A) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show A + 1 + k = (A + k) + 1 by omega, Nat.factorial_succ]; push_cast
    have hpow : (A + (k : ℝ)) ^ A ≤ (A + 1 + (k : ℝ)) ^ A :=
      pow_le_pow_left₀ (by positivity) (by linarith) A
    calc ((A : ℝ) + (k : ℝ) + 1) * (((A + k)! : ℕ) : ℝ)
        ≤ ((A : ℝ) + (k : ℝ) + 1) * ((k ! : ℝ) * ((A + k : ℝ) ^ A)) := by gcongr
      _ ≤ ((A : ℝ) + (k : ℝ) + 1) * ((k ! : ℝ) * ((A + 1 + (k : ℝ)) ^ A)) := by gcongr
      _ = (k ! : ℝ) * ((A + 1 + (k : ℝ)) ^ (A + 1)) := by rw [pow_succ']; ring

lemma factorial_le_sub_factorial_mul_pow (M : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ (((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hkM : k ≤ M
    · rw [show k - (M + 1) = 0 by omega, Nat.factorial_zero, Nat.cast_one, one_mul]
      rw [show k - M = 0 by omega, Nat.factorial_zero, Nat.cast_one, one_mul] at ih
      exact ih.trans (pow_le_pow_right₀ hk1 (Nat.le_succ M))
    · push Not at hkM
      have hfac : (k - M)! = (k - M) * (k - (M + 1))! := by
        rw [show k - M = (k - (M + 1)) + 1 by omega, Nat.factorial_succ]
      have hle : ((k - M : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
      calc (k ! : ℝ)
          ≤ (((k - M)! : ℕ) : ℝ) * ((k : ℝ) ^ M) := ih
        _ = (((k - (M + 1))! : ℕ) : ℝ) * (((k - M : ℕ) : ℝ) * ((k : ℝ) ^ M)) := by
              rw [hfac, Nat.cast_mul]; ring
        _ ≤ (((k - (M + 1))! : ℕ) : ℝ) * ((k : ℝ) * ((k : ℝ) ^ M)) := by gcongr
        _ = (((k - (M + 1))! : ℕ) : ℝ) * ((k : ℝ) ^ (M + 1)) := by rw [pow_succ']

lemma hasDerivAt_ascPochhammer_eval (k : ℕ) (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (ascPochhammer ℝ k).eval s)
      (∑ r ∈ Finset.range k, ∏ s ∈ (Finset.range k).erase r, (w + (s : ℝ))) w := by
  have hprod : ∀ n : ℕ, (fun s : ℝ ↦ (ascPochhammer ℝ n).eval s) =
      fun s : ℝ ↦ ∏ r ∈ Finset.range n, (s + (r : ℝ)) :=
    fun n ↦ funext (ascPochhammer_eval_eq_prod n)
  induction k with
  | zero => simpa using hasDerivAt_const w (1 : ℝ)
  | succ n ih =>
    rw [hprod (n + 1)]; rw [hprod n] at ih
    have hsum : (∑ r ∈ Finset.range (n + 1), ∏ s ∈ (Finset.range (n + 1)).erase r, (w + (s : ℝ))) =
        1 * (∏ r ∈ Finset.range n, (w + (r : ℝ))) +
          (w + (n : ℝ)) * ∑ r ∈ Finset.range n, ∏ s ∈ (Finset.range n).erase r, (w + (s : ℝ)) := by
      rw [Finset.sum_range_succ, add_comm, one_mul, Finset.mul_sum]; congr 1
      · rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.range_add_one, Finset.erase_insert_of_ne (Finset.mem_range.mp hr).ne',
          Finset.prod_insert (fun h ↦ Finset.notMem_range_self (Finset.mem_of_mem_erase h))]
    rw [show (fun s : ℝ ↦ ∏ r ∈ Finset.range (n + 1), (s + (r : ℝ))) =
      fun s : ℝ ↦ (s + (n : ℝ)) * ∏ r ∈ Finset.range n, (s + (r : ℝ)) by
        funext s; rw [Finset.prod_range_succ, mul_comm], hsum]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + (n : ℝ)) 1 w := by
      simpa using (hasDerivAt_id w).add_const (n : ℝ)
    exact hd1.mul ih

/-- Polynomial-growth upper bounds on `(ascPochhammer ℝ k).eval w` and its derivative. -/
lemma ascPochhammer_and_deriv_abs_le (k N : ℕ) (hN1 : 1 ≤ N) {w : ℝ}
    (hwN : |w| + 1 ≤ (N : ℝ)) :
    |(ascPochhammer ℝ k).eval w| ≤ (k ! : ℝ) * ((N + k : ℝ) ^ N) ∧
      |deriv (fun s ↦ (ascPochhammer ℝ k).eval s) w| ≤
        (k : ℝ) * (k ! : ℝ) * ((N + k : ℝ) ^ N) := by
  have hNk_bound : (ascPochhammer ℝ k).eval (N : ℝ) ≤ (k ! : ℝ) * ((N + k : ℝ) ^ N) := by
    have hfac := factorial_mul_ascPochhammer ℝ (N - 1) k
    have hNm : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [Nat.cast_sub hN1]; push_cast; ring
    have hNk : N - 1 + k = N + k - 1 := by omega
    rw [hNm, hNk] at hfac
    have hev : (ascPochhammer ℝ k).eval (N : ℝ) = (((N + k - 1)! / (N - 1)! : ℕ) : ℝ) := by
      have hdvd : (N - 1)! ∣ (N + k - 1)! := by
        rw [← hNk]; exact Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
      rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), mul_comm]; exact hfac
    exact (hev.trans_le (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans
      (Nat.factorial_le (by omega))))).trans (nat_add_factorial_le_factorial_mul_pow N k)
  have hws : ∀ s : ℕ, |w + (s : ℝ)| ≤ (N : ℝ) + (s : ℝ) := fun s ↦ by
    have := abs_add_le w (s : ℝ); rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s)] at this; linarith
  refine ⟨?_, ?_⟩
  · rw [ascPochhammer_eval_eq_prod] at hNk_bound; rw [ascPochhammer_eval_eq_prod, Finset.abs_prod]
    exact (by gcongr; exact hws _ : ∏ s ∈ Finset.range k, |w + (s : ℝ)| ≤
      ∏ s ∈ Finset.range k, ((N : ℝ) + (s : ℝ))).trans hNk_bound
  · rw [(hasDerivAt_ascPochhammer_eval k w).deriv]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (k ! : ℝ) * ((N + k : ℝ) ^ N)) fun r hr ↦ ?_).trans_eq
        (by simp [mul_assoc]))
    refine le_trans ?_ hNk_bound
    rw [ascPochhammer_eval_eq_prod, Finset.abs_prod,
      ← Finset.mul_prod_erase (Finset.range k) (fun s : ℕ ↦ (N : ℝ) + (s : ℝ)) hr]
    have hNr : (1 : ℝ) ≤ (N : ℝ) + (r : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith [Nat.cast_nonneg (α := ℝ) r]
    exact (by gcongr; exact hws _ : ∏ s ∈ Finset.range k, |w + (s : ℝ)| ≤
      ∏ s ∈ Finset.range k, ((N : ℝ) + (s : ℝ))) |> fun _ ↦
      (by gcongr; exact hws _ : ∏ s ∈ (Finset.range k).erase r, |w + (s : ℝ)| ≤
        ∏ s ∈ (Finset.range k).erase r, ((N : ℝ) + (s : ℝ))).trans
        (le_mul_of_one_le_left (Finset.prod_nonneg fun s _ ↦ by positivity) hNr)

/-- Summability of `k ^ M * r ^ k` for `0 ≤ r < 1`. -/
lemma summable_rpow_mul_pow_of_lt_one (M : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ M * r ^ k) := by
  set ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith
  have hr_le_ρ : r ≤ ρ := by dsimp only [ρ]; linarith
  let K : ℕ := Nat.ceil (max M 0); have hMK : M ≤ (K : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
  have habs_lt : |r / ρ| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one hρ_pos]; dsimp only [ρ]; linarith
  have hlim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ K * (r / ρ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one K habs_lt
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hρ_pos.le hρ_lt1) ?_
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (ge_mem_nhds zero_lt_one)] with k hk _
  have hpow_eq : r ^ k = (r / ρ) ^ k * ρ ^ k := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hρ_pos.ne')]
  have hrpow_le : (k : ℝ) ^ M ≤ (k : ℝ) ^ K :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) hMK).trans_eq (Real.rpow_natCast _ K)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hpow_eq,
    show (k : ℝ) ^ M * ((r / ρ) ^ k * ρ ^ k) = ((k : ℝ) ^ M * (r / ρ) ^ k) * ρ ^ k by ring]
  exact ((by gcongr : ((k : ℝ) ^ M * (r / ρ) ^ k) * ρ ^ k ≤
    ((k : ℝ) ^ K * (r / ρ) ^ k) * ρ ^ k).trans (by gcongr)).trans_eq (one_mul _)

/-- Harmonic partial sum bound `∑_{j < k} (j + 1)⁻¹ ≤ 1 + log k` for `1 ≤ k`. -/
lemma sum_inv_nat_le_one_add_log (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < ((k : ℝ) + 1) / (k : ℝ) by positivity)
    rw [inv_div, Real.log_div (by positivity) (by positivity)] at hlog
    have hinv : ((k : ℝ) + 1)⁻¹ = 1 - (k : ℝ) / ((k : ℝ) + 1) := by field_simp; ring
    linarith

end Papers.arxiv_2507_19501
