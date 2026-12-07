module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Markov–Lukács Factorization and 1D EBM Decomposition

Proves the Markov–Lukács representation theorem for real polynomials nonnegative on `[0, ∞)`:
every `Q : Polynomial ℝ` with `∀ x ≥ 0, 0 ≤ Q.eval x` admits `A, B : Polynomial ℝ` such that
`Q = A ^ 2 + X * B ^ 2` with `2 * A.natDegree ≤ Q.natDegree` and
`2 * B.natDegree + 1 ≤ Q.natDegree`.

Applies this factorization together with Lagrange interpolation to decompose any 1D EBM function
`f` on an even-cardinality strictly increasing positive grid `T : Fin (2 * k) → ℝ` into a Case 1
(even-to-odd) component determined by `A` and a Case 2 (odd-to-even) component determined by `B`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open Polynomial Filter Topology

/-! ### Part 1: Markov–Lukács Theorem on `[0, ∞)` -/

private lemma natDegree_sq_add_X_mul_sq (A B : Polynomial ℝ) :
    (A ≠ 0 → 2 * A.natDegree ≤ (A ^ 2 + X * B ^ 2).natDegree) ∧
    (B ≠ 0 → 2 * B.natDegree + 1 ≤ (A ^ 2 + X * B ^ 2).natDegree) := by
  have hA2 : A ≠ 0 → (A ^ 2).natDegree = 2 * A.natDegree := fun hA => by
    rw [sq, natDegree_mul hA hA]; omega
  have hB2_ne : B ≠ 0 → B ^ 2 ≠ 0 := fun hB => pow_ne_zero 2 hB
  have hXB2 : B ≠ 0 → (X * B ^ 2).natDegree = 2 * B.natDegree + 1 := fun hB => by
    rw [natDegree_mul X_ne_zero (hB2_ne hB), natDegree_X, sq, natDegree_mul hB hB]; omega
  by_cases hA : A = 0
  · subst hA
    refine ⟨fun h => (h rfl).elim, fun hB => ?_⟩
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_add, hXB2 hB, le_rfl]
  · by_cases hB : B = 0
    · subst hB
      refine ⟨fun _ => ?_, fun h => (h rfl).elim⟩
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, hA2 hA, le_rfl]
    · have hne : (A ^ 2).natDegree ≠ (X * B ^ 2).natDegree := by
        rw [hA2 hA, hXB2 hB]; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdeg : (A ^ 2 + X * B ^ 2).natDegree = (X * B ^ 2).natDegree :=
          natDegree_add_eq_right_of_natDegree_lt hlt
        rw [hdeg]
        exact ⟨fun _ => (hA2 hA).symm ▸ hlt.le, fun _ => (hXB2 hB).symm.le⟩
      · have hdeg : (A ^ 2 + X * B ^ 2).natDegree = (A ^ 2).natDegree :=
          natDegree_add_eq_left_of_natDegree_lt hgt
        rw [hdeg]
        exact ⟨fun _ => (hA2 hA).symm.le, fun _ => (hXB2 hB).symm ▸ hgt.le⟩

private lemma markov_lukacs_mul {Q₁ Q₂ A₁ B₁ A₂ B₂ : Polynomial ℝ}
    (h1 : Q₁ = A₁ ^ 2 + X * B₁ ^ 2) (h2 : Q₂ = A₂ ^ 2 + X * B₂ ^ 2) :
    Q₁ * Q₂ = (A₁ * A₂ - X * B₁ * B₂) ^ 2 + X * (A₁ * B₂ + A₂ * B₁) ^ 2 := by
  rw [h1, h2]; ring

private lemma nonneg_at_pt_of_nonneg_away {P : Polynomial ℝ} {a : ℝ}
    (hP : ∀ x : ℝ, a < x → 0 ≤ P.eval x) : 0 ≤ P.eval a := by
  have hcont : Continuous (fun x : ℝ => P.eval x) := P.continuous
  have hseq : Tendsto (fun n : ℕ => a + 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp hseq)
    (Eventually.of_forall (fun n => hP _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)))

private lemma markov_lukacs_aux : ∀ (n : ℕ) (Q : Polynomial ℝ),
    Q.natDegree ≤ n → (∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x) →
    ∃ A B : Polynomial ℝ, Q = A ^ 2 + X * B ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hdeg hQ
    by_cases hQ0 : Q = 0
    · exact ⟨0, 0, by simp [hQ0]⟩
    by_cases hd0 : Q.natDegree = 0
    · have hQc : Q = C (Q.eval 0) := by
        rw [eq_C_of_natDegree_eq_zero hd0, eval_C]
      refine ⟨C (Real.sqrt (Q.eval 0)), 0, ?_⟩
      rw [zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, ← C_pow,
        Real.sq_sqrt (hQ 0 le_rfl), ← hQc]
    · have hd_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hd0
      let Qc : Polynomial ℂ := Q.map (algebraMap ℝ ℂ)
      have hQc_deg : 0 < Qc.degree := by
        have hnat : Qc.natDegree = Q.natDegree :=
          natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective Q
        have hne : Qc ≠ 0 :=
          fun h => hQ0 ((Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp h)
        rw [degree_eq_natDegree hne, hnat]
        exact_mod_cast hd_pos
      obtain ⟨z, hz⟩ := Complex.exists_root hQc_deg
      by_cases hzim : z.im = 0
      · let r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [hzim])
        have hQr : Q.eval r = 0 := by
          have h1 : Qc.eval z = 0 := hz
          rw [hz_eq] at h1
          have h2 : Qc.eval (r : ℂ) = ((Q.eval r : ℝ) : ℂ) := by
            dsimp only [Qc]
            rw [eval_map, ← aeval_def]
            simpa using (aeval_algebraMap_apply ℂ r Q)
          rw [h2] at h1
          exact Complex.ofReal_eq_zero.mp h1
        obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hQr
        have hQ₁_ne : Q₁ ≠ 0 := by rintro rfl; rw [mul_zero] at hQ₁; exact hQ0 hQ₁
        have hlin_ne : (X - C r : Polynomial ℝ) ≠ 0 := X_sub_C_ne_zero r
        have hdeg1 : Q₁.natDegree + 1 = Q.natDegree := by
          rw [hQ₁, natDegree_mul hlin_ne hQ₁_ne, natDegree_X_sub_C]; omega
        by_cases hr : r ≤ 0
        · have hQ₁_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q₁.eval x := by
            intro x hx
            rcases eq_or_lt_of_le hx with rfl | hxpos
            · refine nonneg_at_pt_of_nonneg_away (fun y hy => ?_)
              have hval := hQ y hy.le
              rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at hval
              have hpos : 0 < y - r := by linarith
              exact nonneg_of_mul_nonneg_right hval hpos
            · have hval := hQ x hx
              rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at hval
              have hpos : 0 < x - r := by linarith
              exact nonneg_of_mul_nonneg_right hval hpos
          obtain ⟨A₁, B₁, hAB₁⟩ := ih Q₁.natDegree (by omega) Q₁ le_rfl hQ₁_nonneg
          have hlin_rep : X - C r = (C (Real.sqrt (-r))) ^ 2 + X * (1 : Polynomial ℝ) ^ 2 := by
            rw [← C_pow, Real.sq_sqrt (by linarith : 0 ≤ -r), one_pow, mul_one, C_neg]
            ring
          exact ⟨_, _, hQ₁.trans (markov_lukacs_mul hlin_rep hAB₁)⟩
        · push Not at hr
          have hQ₁r : Q₁.eval r = 0 := by
            by_contra hne
            have hcont : Continuous (fun x : ℝ => Q₁.eval x) := Q₁.continuous
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
                (-(Q₁.eval r) / 2) (by linarith)
              let x := r + δ / 2
              have hx_dist : dist x r < δ := by
                rw [Real.dist_eq]; dsimp only [x]
                rw [add_sub_cancel_left, abs_of_pos (by linarith)]
                linarith
              have hqx := hclose hx_dist
              rw [Real.dist_eq] at hqx
              have hQ₁x : Q₁.eval x < 0 := by linarith [(abs_lt.mp hqx).2]
              have hQx : Q.eval x < 0 := by
                rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C]
                exact mul_neg_of_pos_of_neg (by dsimp only [x]; linarith) hQ₁x
              linarith [hQ x (by dsimp only [x]; linarith)]
            · obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
                (Q₁.eval r / 2) (by linarith)
              let δ' := min δ r
              have hδ' : 0 < δ' := lt_min hδ hr
              let x := r - δ' / 2
              have hx_dist : dist x r < δ := by
                rw [Real.dist_eq]; dsimp only [x]
                have : r - δ' / 2 - r = -(δ' / 2) := by ring
                rw [this, abs_neg, abs_of_pos (by linarith)]
                linarith [min_le_left δ r]
              have hqx := hclose hx_dist
              rw [Real.dist_eq] at hqx
              have hQ₁x : 0 < Q₁.eval x := by linarith [(abs_lt.mp hqx).1]
              have hQx : Q.eval x < 0 := by
                rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C]
                exact mul_neg_of_neg_of_pos (by dsimp only [x]; linarith) hQ₁x
              have hx0 : 0 ≤ x := by dsimp only [x]; linarith [min_le_right δ r]
              linarith [hQ x hx0]
          obtain ⟨Q₂, hQ₂⟩ := dvd_iff_isRoot.mpr hQ₁r
          have hQ₂_ne : Q₂ ≠ 0 := by rintro rfl; rw [mul_zero] at hQ₂; exact hQ₁_ne hQ₂
          have hdeg2 : Q₂.natDegree + 2 = Q.natDegree := by
            have : Q₂.natDegree + 1 = Q₁.natDegree := by
              rw [hQ₂, natDegree_mul hlin_ne hQ₂_ne, natDegree_X_sub_C]; omega
            omega
          have hQ₂_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q₂.eval x := by
            intro x hx
            by_cases hxr : x = r
            · subst hxr
              refine nonneg_at_pt_of_nonneg_away (fun y hy => ?_)
              have hval := hQ y (by linarith)
              rw [hQ₁, hQ₂, ← mul_assoc, eval_mul, eval_mul, eval_sub, eval_X, eval_C] at hval
              have hsq : 0 < (y - r) * (y - r) := mul_pos (by linarith) (by linarith)
              exact nonneg_of_mul_nonneg_right hval hsq
            · have hval := hQ x hx
              rw [hQ₁, hQ₂, ← mul_assoc, eval_mul, eval_mul, eval_sub, eval_X, eval_C] at hval
              have hsq : 0 < (x - r) * (x - r) := mul_self_pos.mpr (sub_ne_zero.mpr hxr)
              exact nonneg_of_mul_nonneg_right hval hsq
          obtain ⟨A₂, B₂, hAB₂⟩ := ih Q₂.natDegree (by omega) Q₂ le_rfl hQ₂_nonneg
          refine ⟨(X - C r) * A₂, (X - C r) * B₂, ?_⟩
          rw [hQ₁, hQ₂, hAB₂]; ring
      · -- Non-real complex root `z.im ≠ 0`: factor out real quadratic `q = (X - z.re)^2 + z.im^2`
        let q : Polynomial ℝ := (X - C z.re) ^ 2 + C (z.im ^ 2)
        have hq_eq : q = X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) := by
          dsimp only [q]; simp only [C_mul, C_add, C_pow, C_ofNat]; ring
        have hq_monic : q.Monic := by
          rw [hq_eq]
          have h1 : (X ^ 2 : Polynomial ℝ).Monic := monic_X_pow 2
          have h2 : (-C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : Polynomial ℝ).degree <
              (X ^ 2 : Polynomial ℝ).degree := by
            rw [degree_X_pow]
            refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
            · rw [neg_mul, degree_neg]
              exact lt_of_le_of_lt (degree_C_mul_X_le _) (by norm_num)
            · exact lt_of_le_of_lt degree_C_le (by norm_num)
          have hrew : X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) =
              X ^ 2 + (-C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)) := by ring
          rw [hrew]
          exact h1.add_of_left h2
        have hq_natDeg : q.natDegree = 2 := by
          rw [hq_eq]
          have h2 : (-C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) : Polynomial ℝ).natDegree <
              (X ^ 2 : Polynomial ℝ).natDegree := by
            rw [natDegree_X_pow]
            refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
            · rw [neg_mul, natDegree_neg]
              exact lt_of_le_of_lt (le_trans (natDegree_C_mul_le _ _) (by rw [natDegree_X]))
                (by norm_num)
            · rw [natDegree_C]; norm_num
          have hrew : X ^ 2 - C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) =
              X ^ 2 + (-C (2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2)) := by ring
          rw [hrew, natDegree_add_eq_left_of_natDegree_lt h2, natDegree_X_pow]
        have hq_deg : q.degree = 2 := by
          rw [degree_eq_natDegree hq_monic.ne_zero, hq_natDeg]; rfl
        let Q₁ := Q /ₘ q
        let R := Q %ₘ q
        have hdiv : R + q * Q₁ = Q := modByMonic_add_div Q q
        have hR_deg : R.degree < 2 := by
          rw [← hq_deg]; exact degree_modByMonic_lt Q hq_monic
        have hR_eq : R = C (R.coeff 1) * X + C (R.coeff 0) := by
          ext k
          match k with
          | 0 => simp
          | 1 => simp
          | k + 2 =>
            simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
            have h0 : R.coeff (k + 2) = 0 := coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le hR_deg (by exact_mod_cast (show 2 ≤ k + 2 by omega)))
            simp [h0]
        have hqz : (q.map (algebraMap ℝ ℂ)).eval z = 0 := by
          dsimp only [q]
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
            eval_add, eval_pow, eval_sub, eval_X, eval_C]
          apply Complex.ext <;> simp [sq]
        have hRz : (R.map (algebraMap ℝ ℂ)).eval z = 0 := by
          have hQmap := congr_arg (fun p : Polynomial ℝ => (p.map (algebraMap ℝ ℂ)).eval z) hdiv
          simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hqz,
            zero_mul, add_zero] at hQmap
          exact hQmap.trans hz
        have hR1 : R.coeff 1 = 0 := by
          rw [hR_eq] at hRz
          simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, eval_add, eval_mul,
            eval_C, eval_X] at hRz
          have him := congr_arg Complex.im hRz
          simp at him
          exact him.resolve_right hzim
        have hR0 : R.coeff 0 = 0 := by
          rw [hR_eq, hR1, map_zero, zero_mul, zero_add] at hRz
          simp only [map_C, eval_C] at hRz
          exact Complex.ofReal_eq_zero.mp hRz
        have hR_zero : R = 0 := by rw [hR_eq, hR1, hR0]; simp
        have hQ_fac : Q = q * Q₁ := by rw [← hdiv, hR_zero, zero_add]
        have hQ₁_ne : Q₁ ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ_fac; exact hQ0 hQ_fac
        have hdeg1 : Q₁.natDegree + 2 = Q.natDegree := by
          rw [hQ_fac, natDegree_mul hq_monic.ne_zero hQ₁_ne, hq_natDeg]; omega
        have hq_pos : ∀ x : ℝ, 0 < q.eval x := by
          intro x
          dsimp only [q]
          simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
          have : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzim
          positivity
        have hQ₁_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q₁.eval x := by
          intro x hx
          have hval := hQ x hx
          rw [hQ_fac, eval_mul] at hval
          exact nonneg_of_mul_nonneg_right hval (hq_pos x)
        obtain ⟨A₁, B₁, hAB₁⟩ := ih Q₁.natDegree (by omega) Q₁ le_rfl hQ₁_nonneg
        let rad : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
        have hrad_sq : rad ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
        have hrad_ge : z.re ≤ rad := by
          have h1 : z.re ^ 2 ≤ rad ^ 2 := by rw [hrad_sq]; nlinarith [sq_nonneg z.im]
          have h2 : |z.re| ≤ |rad| := sq_le_sq.mp h1
          rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h2
          exact le_trans (le_abs_self z.re) h2
        have hq_rep : q = (X - C rad) ^ 2 + X * (C (Real.sqrt (2 * (rad - z.re)))) ^ 2 := by
          rw [hq_eq, ← C_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * (rad - z.re)), ← hrad_sq]
          simp only [C_mul, C_sub, C_pow, C_ofNat]
          ring
        exact ⟨_, _, hQ_fac.trans (markov_lukacs_mul hq_rep hAB₁)⟩

public section

/-- **Markov–Lukács Theorem on `[0, ∞)`**: every real polynomial `Q` nonnegative on `[0, ∞)` can
be written as `Q = A ^ 2 + X * B ^ 2` with `2 * A.natDegree ≤ Q.natDegree` (when `A ≠ 0`) and
`2 * B.natDegree + 1 ≤ Q.natDegree` (when `B ≠ 0`). -/
theorem markov_lukacs (Q : Polynomial ℝ) (hQ : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x) :
    ∃ A B : Polynomial ℝ,
      Q = A ^ 2 + X * B ^ 2 ∧
      (A ≠ 0 → 2 * A.natDegree ≤ Q.natDegree) ∧
      (B ≠ 0 → 2 * B.natDegree + 1 ≤ Q.natDegree) := by
  obtain ⟨A, B, hAB⟩ := markov_lukacs_aux Q.natDegree Q le_rfl hQ
  have hdeg := natDegree_sq_add_X_mul_sq A B
  rw [← hAB] at hdeg
  exact ⟨A, B, hAB, hdeg.1, hdeg.2⟩

/-! ### Part 2: Grid Denominators, Lagrange Interpolation & 1D EBM Decomposition -/

/-- Even index `2 * i` in `Fin (2 * k)`. -/
@[expose] def evenIdx {k : ℕ} (i : Fin k) : Fin (2 * k) := ⟨2 * i.1, by omega⟩

lemma evenIdx_val {k : ℕ} (i : Fin k) : (evenIdx i).1 = 2 * i.1 := rfl

/-- Odd index `2 * j + 1` in `Fin (2 * k)`. -/
@[expose] def oddIdx {k : ℕ} (j : Fin k) : Fin (2 * k) := ⟨2 * j.1 + 1, by omega⟩

lemma oddIdx_val {k : ℕ} (j : Fin k) : (oddIdx j).1 = 2 * j.1 + 1 := rfl

/-- Nodal denominator `D_r = ∏_{s ≠ r} (T s - T r)` for a strictly increasing grid `T`. -/
@[expose] noncomputable def gridDenom {m : ℕ} (T : Fin m → ℝ) (r : Fin m) : ℝ :=
  ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (T s - T r)

lemma gridDenom_eq {m : ℕ} (T : Fin m → ℝ) (r : Fin m) :
    gridDenom T r = ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (T s - T r) :=
  rfl

lemma gridDenom_ne_zero {m : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) (r : Fin m) :
    gridDenom T r ≠ 0 := by
  unfold gridDenom
  refine Finset.prod_ne_zero_iff.mpr (fun s hs => ?_)
  exact sub_ne_zero.mpr (hT.injective.ne (Finset.mem_erase.mp hs).1)

lemma gridDenom_sign {m : ℕ} {T : Fin m → ℝ} (hT : StrictMono T) (r : Fin m) :
    0 < (-1 : ℝ) ^ r.1 * gridDenom T r := by
  classical
  let Slt : Finset (Fin m) := Finset.univ.filter (fun s : Fin m => s < r)
  let Sgt : Finset (Fin m) := Finset.univ.filter (fun s : Fin m => r < s)
  have hunion : (Finset.univ : Finset (Fin m)).erase r = Slt ∪ Sgt := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, Slt, Sgt]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [Finset.mem_filter, Slt, Sgt] at hs1 hs2
    exact lt_asymm hs1.2 hs2.2
  have hcard : Slt.card = r.1 := by
    have hbij : Slt = (Finset.univ : Finset (Fin r.1)).image
        (fun i : Fin r.1 => (⟨i.1, lt_trans i.2 r.2⟩ : Fin m)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Slt]
      constructor
      · intro hs; exact ⟨⟨s.1, hs⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact i.2
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Fin.ext (by simpa using congr_arg Fin.val hab)
  have hlt_prod : ∏ s ∈ Slt, (T s - T r) = (-1 : ℝ) ^ r.1 * ∏ s ∈ Slt, (T r - T s) := by
    have hrew : ∀ s ∈ Slt, T s - T r = (-1 : ℝ) * (T r - T s) := fun s _ => by ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hpos1 : 0 < ∏ s ∈ Slt, (T r - T s) :=
    Finset.prod_pos (fun s hs => sub_pos.mpr (hT (Finset.mem_filter.mp hs).2))
  have hpos2 : 0 < ∏ s ∈ Sgt, (T s - T r) :=
    Finset.prod_pos (fun s hs => sub_pos.mpr (hT (Finset.mem_filter.mp hs).2))
  have heq : (-1 : ℝ) ^ r.1 * gridDenom T r =
      ((-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ r.1) * ((∏ s ∈ Slt, (T r - T s)) * ∏ s ∈ Sgt, (T s - T r)) := by
    unfold gridDenom
    rw [hunion, Finset.prod_union hdisj, hlt_prod]
    ring
  rw [heq]
  have hsq : (-1 : ℝ) ^ r.1 * (-1 : ℝ) ^ r.1 = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hsq, one_mul]
  exact mul_pos hpos1 hpos2

lemma gridDenom_even_pos {k : ℕ} {T : Fin (2 * k) → ℝ} (hT : StrictMono T) (i : Fin k) :
    0 < gridDenom T (evenIdx i) := by
  have h := gridDenom_sign hT (evenIdx i)
  have hpow : (-1 : ℝ) ^ (evenIdx i).1 = 1 := by
    change (-1 : ℝ) ^ (2 * i.1) = 1
    rw [pow_mul]; norm_num
  rwa [hpow, one_mul] at h

lemma gridDenom_odd_neg {k : ℕ} {T : Fin (2 * k) → ℝ} (hT : StrictMono T) (j : Fin k) :
    gridDenom T (oddIdx j) < 0 := by
  have h := gridDenom_sign hT (oddIdx j)
  have hpow : (-1 : ℝ) ^ (oddIdx j).1 = -1 := by
    change (-1 : ℝ) ^ (2 * j.1 + 1) = -1
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at h
  linarith

/-- Lagrange interpolation for any polynomial `P` of degree `< m` at the `m` distinct nodes
`-T r`. -/
lemma lagrange_eval_neg {m : ℕ} {T : Fin m → ℝ} (hT : StrictMono T)
    {P : Polynomial ℝ} (hdeg : P.natDegree < m) :
    P = ∑ r : Fin m, C (P.eval (-T r) / gridDenom T r) *
      ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X + C (T s)) := by
  classical
  let R : Polynomial ℝ := ∑ r : Fin m, C (P.eval (-T r) / gridDenom T r) *
    ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X + C (T s))
  have hterm_deg : ∀ r : Fin m,
      (C (P.eval (-T r) / gridDenom T r) *
        ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X + C (T s))).natDegree ≤ m - 1 := by
    intro r
    have hprod_deg : (∏ s ∈ (Finset.univ : Finset (Fin m)).erase r,
        (X + C (T s))).natDegree ≤ m - 1 := by
      refine le_trans (natDegree_prod_le _ _) ?_
      have h1 : ∀ s ∈ (Finset.univ : Finset (Fin m)).erase r,
          (X + C (T s) : Polynomial ℝ).natDegree = 1 := fun s _ => natDegree_X_add_C (T s)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    exact le_trans (natDegree_C_mul_le _ _) hprod_deg
  have hR_deg : R.natDegree ≤ m - 1 := natDegree_sum_le_of_forall_le _ _ (fun r _ => hterm_deg r)
  have hdiff_deg : (P - R).natDegree < m := by
    have hm : 0 < m := by omega
    refine lt_of_le_of_lt (natDegree_sub_le P R) (max_lt hdeg (by omega))
  have hdiff_root : ∀ r0 : Fin m, (P - R).IsRoot (-T r0) := by
    intro r0
    change (P - R).eval (-T r0) = 0
    rw [eval_sub, sub_eq_zero]
    symm
    dsimp only [R]
    rw [← coe_evalRingHom, map_sum]
    rw [Finset.sum_eq_single r0]
    · rw [map_mul, map_prod]
      have hprod : ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r0,
          (evalRingHom (-T r0)) (X + C (T s)) = gridDenom T r0 := by
        unfold gridDenom
        refine Finset.prod_congr rfl (fun s _ => ?_)
        simp [coe_evalRingHom]; ring
      rw [hprod]
      simp only [coe_evalRingHom, eval_C]
      exact div_mul_cancel₀ _ (gridDenom_ne_zero hT r0)
    · intro r _ hrne
      rw [map_mul, map_prod]
      have hr0_mem : r0 ∈ (Finset.univ : Finset (Fin m)).erase r :=
        Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ r0⟩
      have hzero : ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r,
          (evalRingHom (-T r0)) (X + C (T s)) = 0 :=
        Finset.prod_eq_zero hr0_mem (by simp [coe_evalRingHom])
      rw [hzero, mul_zero]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hzero : P - R = 0 := by
    by_contra hne
    have hcard_le : (P - R).roots.toFinset.card ≤ (P - R).natDegree :=
      le_trans (Multiset.toFinset_card_le _) (card_roots' (P - R))
    have hsub : (Finset.univ.image (fun r : Fin m => -T r)) ⊆ (P - R).roots.toFinset := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hne]
      exact hdiff_root r
    have hcard_img : (Finset.univ.image (fun r : Fin m => -T r)).card = m := by
      rw [Finset.card_image_of_injective _ (fun a b hab => hT.injective (neg_inj.mp hab)),
        Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    omega
  exact sub_eq_zero.mp hzero

/-- Vanishing sum identity for Lagrange weights of any polynomial `P` with `natDegree P + 1 < m`. -/
lemma lagrange_zero_sum {m : ℕ} {T : Fin m → ℝ} (hT : StrictMono T)
    {P : Polynomial ℝ} (hdeg : P.natDegree + 1 < m) :
    ∑ r : Fin m, P.eval (-T r) / gridDenom T r = 0 := by
  classical
  have hlag := lagrange_eval_neg hT (by omega : P.natDegree < m)
  have hcoeff := congr_arg (fun q : Polynomial ℝ => q.coeff (m - 1)) hlag
  have hLHS : P.coeff (m - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hLHS] at hcoeff
  change 0 = (lcoeff ℝ (m - 1)) _ at hcoeff
  rw [map_sum] at hcoeff
  simp only [lcoeff_apply] at hcoeff
  have hterm : ∀ r : Fin m,
      (C (P.eval (-T r) / gridDenom T r) *
        ∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X + C (T s))).coeff (m - 1) =
      P.eval (-T r) / gridDenom T r := by
    intro r
    rw [coeff_C_mul]
    have hmonic : (∏ s ∈ (Finset.univ : Finset (Fin m)).erase r, (X + C (T s))).Monic :=
      monic_prod_of_monic _ _ (fun s _ => monic_X_add_C (T s))
    have hdeg_prod : (∏ s ∈ (Finset.univ : Finset (Fin m)).erase r,
        (X + C (T s))).natDegree = m - 1 := by
      rw [natDegree_prod_of_monic _ _ (fun s _ => monic_X_add_C (T s))]
      have h1 : ∀ s ∈ (Finset.univ : Finset (Fin m)).erase r,
          (X + C (T s) : Polynomial ℝ).natDegree = 1 := fun s _ => natDegree_X_add_C (T s)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hlc : (∏ s ∈ (Finset.univ : Finset (Fin m)).erase r,
        (X + C (T s))).coeff (m - 1) = 1 := by
      rw [← hdeg_prod]; exact hmonic.leadingCoeff
    rw [hlc, mul_one]
  simp_rw [hterm] at hcoeff
  exact hcoeff.symm

/-- **1D EBM Markov–Lukács Decomposition**: every 1D EBM function `f` on an even-cardinality
strictly increasing positive grid `T : Fin (2 * k) → ℝ` (`k ≥ 2`) splits as `f = f₁ + f₂` where
`f₁ r = - (A(-T r))² / gridDenom T r` (Case 1, `deg A ≤ k - 1`) and
`f₂ r = T r * (B(-T r))² / gridDenom T r` (Case 2, `deg B ≤ k - 2`). -/
theorem ebm_decompose_case12 {k : ℕ} (hk : 2 ≤ k) {T : Fin (2 * k) → ℝ}
    (hT : StrictMono T) (hT0 : 0 < T ⟨0, by omega⟩)
    {f : Fin (2 * k) → ℝ}
    (hsum : ∑ r : Fin (2 * k), f r = 0)
    (hStieltjes : ∀ lam : ℝ, 0 < lam → ∑ r : Fin (2 * k), f r / (T r + lam) ≤ 0) :
    ∃ A B : Polynomial ℝ,
      A.natDegree ≤ k - 1 ∧ B.natDegree ≤ k - 2 ∧
      ∀ r : Fin (2 * k),
        f r = -((A.eval (-T r)) ^ 2 / gridDenom T r) +
          T r * (B.eval (-T r)) ^ 2 / gridDenom T r := by
  classical
  let Q : Polynomial ℝ :=
    -(∑ r : Fin (2 * k), C (f r) *
      ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (X + C (T s)))
  have hT_pos : ∀ r : Fin (2 * k), 0 < T r := fun r => by
    rcases eq_or_lt_of_le (Nat.zero_le r.1) with hr | hr
    · have : r = ⟨0, by omega⟩ := Fin.ext hr.symm
      rw [this]; exact hT0
    · exact lt_trans hT0 (hT (show (⟨0, by omega⟩ : Fin (2 * k)) < r from hr))
  have hQ_eval : ∀ t : ℝ, Q.eval t =
      -(∑ r : Fin (2 * k), f r *
        ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (t + T s)) := by
    intro t
    dsimp only [Q]
    rw [eval_neg, ← coe_evalRingHom, map_sum]
    congr 1
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [map_mul, map_prod]
    simp [coe_evalRingHom]
  have hQ_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x := by
    have hpos : ∀ lam : ℝ, 0 < lam → 0 ≤ Q.eval lam := by
      intro lam hlam
      rw [hQ_eval lam]
      have hrew : ∑ r : Fin (2 * k), f r *
            ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (lam + T s) =
          (∏ s : Fin (2 * k), (lam + T s)) * ∑ r : Fin (2 * k), f r / (T r + lam) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hsplit : ∏ s : Fin (2 * k), (lam + T s) =
            (lam + T r) * ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (lam + T s) :=
          (Finset.mul_prod_erase Finset.univ (fun s => lam + T s) (Finset.mem_univ r)).symm
        rw [hsplit]
        have hpos_r : 0 < T r + lam := add_pos (hT_pos r) hlam
        have hne : T r + lam ≠ 0 := hpos_r.ne'
        have hcomm : lam + T r = T r + lam := add_comm _ _
        rw [hcomm]; field_simp
      rw [hrew]
      have hprod_pos : 0 < ∏ s : Fin (2 * k), (lam + T s) :=
        Finset.prod_pos (fun s _ => add_pos hlam (hT_pos s))
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hprod_pos.le (hStieltjes lam hlam))
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · exact nonneg_at_pt_of_nonneg_away hpos
    · exact hpos x hxpos
  have hQ_deg : Q.natDegree ≤ 2 * k - 2 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr (fun d hd => ?_)
    dsimp only [Q]
    rw [coeff_neg, neg_eq_zero]
    change (lcoeff ℝ d) _ = 0
    rw [map_sum]
    simp only [lcoeff_apply]
    have hprod_deg : ∀ r : Fin (2 * k),
        (∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (X + C (T s))).natDegree =
        2 * k - 1 := by
      intro r
      rw [natDegree_prod_of_monic _ _ (fun s _ => monic_X_add_C (T s))]
      have h1 : ∀ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r,
          (X + C (T s) : Polynomial ℝ).natDegree = 1 := fun s _ => natDegree_X_add_C (T s)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    by_cases hd1 : d = 2 * k - 1
    · subst hd1
      have hterm : ∀ r : Fin (2 * k),
          (C (f r) * ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r,
            (X + C (T s))).coeff (2 * k - 1) = f r := by
        intro r
        rw [coeff_C_mul]
        have hmonic : (∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (X + C (T s))).Monic :=
          monic_prod_of_monic _ _ (fun s _ => monic_X_add_C (T s))
        rw [← hprod_deg r]
        change f r * (∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r,
          (X + C (T s))).leadingCoeff = f r
        rw [hmonic.leadingCoeff, mul_one]
      simp_rw [hterm]
      exact hsum
    · refine Finset.sum_eq_zero (fun r _ => ?_)
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hprod_deg r]; omega), mul_zero]
  obtain ⟨A, B, hAB, hAdeg, hBdeg⟩ := markov_lukacs Q hQ_nonneg
  refine ⟨A, B, ?_, ?_, ?_⟩
  · by_cases hA0 : A = 0
    · simp [hA0]
    · have := hAdeg hA0; omega
  · by_cases hB0 : B = 0
    · simp [hB0]
    · have := hBdeg hB0; omega
  · intro r0
    have hev1 : Q.eval (-T r0) = -f r0 * gridDenom T r0 := by
      rw [hQ_eval (-T r0)]
      rw [Finset.sum_eq_single r0]
      · unfold gridDenom
        have hprod : ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r0, (-T r0 + T s) =
            ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r0, (T s - T r0) :=
          Finset.prod_congr rfl (fun s _ => by ring)
        rw [hprod]; ring
      · intro r _ hrne
        have hr0_mem : r0 ∈ (Finset.univ : Finset (Fin (2 * k))).erase r :=
          Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ r0⟩
        have hz : ∏ s ∈ (Finset.univ : Finset (Fin (2 * k))).erase r, (-T r0 + T s) = 0 :=
          Finset.prod_eq_zero hr0_mem (by ring)
        rw [hz, mul_zero]
      · intro h; exact (h (Finset.mem_univ r0)).elim
    have hev2 : Q.eval (-T r0) = (A.eval (-T r0)) ^ 2 + (-T r0) * (B.eval (-T r0)) ^ 2 := by
      rw [hAB, eval_add, eval_pow, eval_mul, eval_X, eval_pow]
    have hDne : gridDenom T r0 ≠ 0 := gridDenom_ne_zero hT r0
    have heq : -f r0 * gridDenom T r0 = (A.eval (-T r0)) ^ 2 - T r0 * (B.eval (-T r0)) ^ 2 := by
      linarith
    apply mul_right_cancel₀ hDne
    field_simp [hDne]
    linarith

end

end Papers.arxiv_2507_04015
