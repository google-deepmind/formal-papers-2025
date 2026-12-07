module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Rubin, Sahil Loomba, Nick S.
   Jones, "Limits of message passing for node classification: How class-bottlenecks restrict
   signal-to-noise ratio", arXiv:2508.17822 (v1), https://arxiv.org/abs/2508.17822. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.SparseGeodesic
import Papers.arxiv_2508_17822.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Helper Lemmas for Shifted Poisson Moments and Sparse Geodesic Conditioning

Internal quantitative helper lemmas shared by `PoissonAndEnsembles.lean` for:
- `inv_add_one_pow_ge_tangent`: convexity tangent lower bound for `(1 + x)⁻ᵏ`,
- `expectedAdjMatrix_pow_lb_all`: induction for `expectedAdjMatrix_pow_lb_of_no_bottlenecks`,
- `pow_moorePenroseSymmAdj_le_one`, `damped_diag_ge_one_third_of_le_one`,
  `integral_cond_le_of_setIntegral_le`, `condExp_symm_upper_factor`,
  `condExp_symm_lower_factor`: elementary spectral and conditioning inequalities.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators unitInterval

namespace Papers.arxiv_2508_17822

lemma inv_add_one_pow_ge_tangent (k : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    ((1 + t) ^ k)⁻¹ - (k : ℝ) * ((1 + t) ^ (k + 1))⁻¹ * (x - t) ≤ ((1 + x) ^ k)⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ ((1 + u) ^ k)⁻¹
  have hderiv : ∀ u : ℝ, 0 ≤ u →
      HasDerivAt g (-(k : ℝ) * ((1 + u) ^ (k + 1))⁻¹) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ (1 + y) ^ k) ((k : ℝ) * (1 + u) ^ (k - 1)) u := by
      have hlin : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 u := (hasDerivAt_id' u).const_add 1
      have hp := hlin.pow k
      rw [mul_one] at hp
      exact hp
    have hne : (1 + u) ^ k ≠ 0 := pow_ne_zero k (by linarith)
    convert HasDerivAt.inv h1 hne using 1
    rcases k with _ | k
    · simp
    · have hu1 : 1 + u ≠ 0 := by linarith
      simp only [Nat.add_sub_cancel]
      field_simp [hu1]
      ring
  have hmono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      -(k : ℝ) * ((1 + a) ^ (k + 1))⁻¹ ≤ -(k : ℝ) * ((1 + b) ^ (k + 1))⁻¹ := by
    intro a b ha hab
    have hpow : (1 + a) ^ (k + 1) ≤ (1 + b) ^ (k + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (k + 1)
    have hinv : ((1 + b) ^ (k + 1))⁻¹ ≤ ((1 + a) ^ (k + 1))⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) (k + 1)) hpow
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hcont : ContinuousOn g (Set.Icc x t) := fun u hu ↦
      (hderiv u (hx.trans hu.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo x t, HasDerivAt g (-(k : ℝ) * ((1 + u) ^ (k + 1))⁻¹) u :=
      fun u hu ↦ hderiv u (hx.trans hu.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hlt hcont hdiff
    have hgc : -(k : ℝ) * ((1 + c) ^ (k + 1))⁻¹ ≤ -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹ :=
      hmono (hx.trans hc.1.le) hc.2.le
    have hdiv : (g t - g x) / (t - x) ≤ -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹ := by
      rw [← hslope]; exact hgc
    have hsub : 0 < t - x := sub_pos.mpr hlt
    have hmul' := (div_le_iff₀ hsub).mp hdiv
    dsimp [g] at hmul'
    linarith
  · simp
  · have hcont : ContinuousOn g (Set.Icc t x) := fun u hu ↦
      (hderiv u (ht.trans hu.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo t x, HasDerivAt g (-(k : ℝ) * ((1 + u) ^ (k + 1))⁻¹) u :=
      fun u hu ↦ hderiv u (ht.trans hu.1.le)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hgt hcont hdiff
    have hgc : -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹ ≤ -(k : ℝ) * ((1 + c) ^ (k + 1))⁻¹ :=
      hmono ht hc.1.le
    have hdiv : -(k : ℝ) * ((1 + t) ^ (k + 1))⁻¹ ≤ (g x - g t) / (x - t) := by
      rw [← hslope]; exact hgc
    have hsub : 0 < x - t := sub_pos.mpr hgt
    have hmul' := (le_div_iff₀ hsub).mp hdiv
    dsimp [g] at hmul'
    linarith

lemma abs_sub_one_sub_exp_neg_le_aux {x : ℝ} (hx : 0 ≤ x) :
    |1 - Real.exp (-x) - x| ≤ x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
  have hf_le : ∀ t ≥ 0, f t ≤ 0 := fun t ht ↦ by
    have hdiff : AntitoneOn f (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun u hu ↦ ?_
      have hd : HasDerivAt f (1 - Real.exp (-u) - u) u := by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-u)) u := by
          simpa using ((hasDerivAt_id' u).neg).exp
        have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (0 - 1 + 2 * u / 2) u := by
          convert ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).add
            (((hasDerivAt_id' u).pow 2).div_const 2) using 1; simp
        convert h1.sub h2 using 1; ring
      rw [hd.deriv]; linarith [Real.add_one_le_exp (-u)]
    have h0 : f 0 = 0 := by simp [f]
    exact (hdiff (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht).trans_eq h0
  have hfx : Real.exp (-x) - (1 - x + x ^ 2 / 2) ≤ 0 := hf_le x hx
  exact abs_le.mpr ⟨by linarith, by linarith [Real.add_one_le_exp (-x), sq_nonneg x]⟩

lemma pow_moorePenroseSymmAdj_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (i j : V) :
    (G.moorePenroseSymmAdj ^ r) i j ≤ 1 := by
  let _ := Classical.decRel G.Adj
  let M := G.moorePenroseSymmAdj
  let v : V → ℝ := fun u ↦ if G.degree u = 0 then 1 else Real.sqrt (G.degree u : ℝ)
  have hv_pos : ∀ u : V, 0 < v u := fun u ↦ by
    dsimp [v]; split_ifs with h0
    · exact zero_lt_one
    · exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))
  have hMv : ∀ u : V, (M *ᵥ v) u ≤ v u := fun u ↦ by
    rw [Matrix.mulVec, dotProduct]
    by_cases hu0 : G.degree u = 0
    · have hadj : ∀ w : V, ¬ G.Adj u w := fun w h ↦ by
        have : 0 < G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset u w).mpr h⟩
        omega
      have hsum0 : ∑ w : V, M u w * v w = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by simp [M, SimpleGraph.moorePenroseSymmAdj_apply, hadj w]
      rw [hsum0]; exact (hv_pos u).le
    · have hterm : ∀ w : V, M u w * v w =
          if G.Adj u w then (Real.sqrt (G.degree u : ℝ))⁻¹ else 0 := fun w ↦ by
        rw [show M u w = G.moorePenroseSymmAdj u w from rfl, SimpleGraph.moorePenroseSymmAdj_apply]
        by_cases hadj : G.Adj u w
        · have hw0 : G.degree w ≠ 0 := by
            have : 0 < G.degree w := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset w u).mpr hadj.symm⟩
            omega
          simp only [hadj, ↓reduceIte, v, hw0]
          rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
          field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw0))).ne']
        · simp [hadj]
      simp_rw [hterm]
      have hfilt : Finset.univ.filter (fun w ↦ G.Adj u w) = G.neighborFinset u := by
        ext w; simp [G.mem_neighborFinset]
      have hcard : (∑ w : V, if G.Adj u w then (Real.sqrt (G.degree u : ℝ))⁻¹ else 0) =
          (G.degree u : ℝ) * (Real.sqrt (G.degree u : ℝ))⁻¹ := by
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
          G.card_neighborFinset_eq_degree]
      rw [hcard, show (G.degree u : ℝ) * (Real.sqrt (G.degree u : ℝ))⁻¹ =
          Real.sqrt (G.degree u : ℝ) from by
        field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0))).ne']
        exact (Real.sq_sqrt (Nat.cast_nonneg _)).symm]
      simp [v, hu0]
  have hMrv : ∀ (k : ℕ) (u : V), ((M ^ k) *ᵥ v) u ≤ v u := fun k ↦ by
    induction k with
    | zero => intro u; simp
    | succ k ih =>
        intro u
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
        exact (Finset.sum_le_sum fun w _ ↦
          mul_le_mul_of_nonneg_left (ih w) (G.moorePenroseSymmAdj_nonneg u w)).trans (hMv u)
  have hpair : ∀ a b : V, (M ^ r) a b ≤ v a / v b := fun a b ↦
    (le_div_iff₀ (hv_pos b)).mpr ((Finset.single_le_sum (fun w _ ↦
      mul_nonneg (pow_moorePenroseSymmAdj_nonneg G r a w) (hv_pos w).le)
      (Finset.mem_univ b)).trans (hMrv r a))
  have hsymm : (M ^ r) i j = (M ^ r) j i :=
    Matrix.IsSymm.apply (G.isSymm_moorePenroseSymmAdj.pow r) j i
  have hsq : ((M ^ r) i j) ^ 2 ≤ 1 := by
    have hmul := mul_le_mul (hpair i j) (hsymm ▸ hpair j i)
      (pow_moorePenroseSymmAdj_nonneg G r i j) (by positivity)
    rw [← sq] at hmul
    exact hmul.trans_eq (by field_simp [(hv_pos i).ne', (hv_pos j).ne'])
  nlinarith [pow_moorePenroseSymmAdj_nonneg G r i j]

lemma damped_diag_ge_one_third_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 / 3 : ℝ) ≤ x⁻¹ - x⁻¹ ^ 2 * (1 - Real.exp (-x)) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hderiv : ∀ t : ℝ, 0 ≤ t → 0 ≤ deriv g t := fun t ht ↦ by
    have hd : HasDerivAt g (-Real.exp (-t) + 1 - t + t ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
        simpa using ((hasDerivAt_id' t).neg).exp
      have h2 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - u ^ 3 / 6)
          (0 - 1 + 2 * t / 2 - 3 * t ^ 2 / 6) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add
          (((hasDerivAt_id' t).pow 2).div_const 2)).sub
          (((hasDerivAt_id' t).pow 3).div_const 6) using 1; simp
      convert h1.sub h2 using 1; ring
    rw [hd.deriv]
    have hquad := (abs_le.mp (abs_sub_one_sub_exp_neg_le_aux ht)).1
    linarith
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      fun t ht ↦ hderiv t (interior_subset ht)
  have hg0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx0.le hx0.le
  have hg0_val : g 0 = 0 := by norm_num [g]
  rw [hg0_val] at hg0
  have hexp : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by dsimp [g] at hg0; linarith
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith
  have hdiv : (1 / 3 : ℝ) ≤ (x - 1 + Real.exp (-x)) / x ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hx0)]; linarith
  refine hdiv.trans_eq ?_; field_simp [hx0.ne']; ring

lemma integral_cond_le_of_setIntegral_le {V : Type*} [Finite V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (S : Set (SimpleGraph V)) (f : SimpleGraph V → ℝ) (hf_nn : ∀ G, 0 ≤ f G)
    {A B : ℝ} (hset : ∫ G in S, f G ∂μ ≤ A) (hmeas : B ≤ μ.real S) :
    B * ∫ G, f G ∂(μ[| S]) ≤ A := by
  by_cases h0 : μ S = 0
  · rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero h0]
    simp only [integral_zero_measure, mul_zero]
    exact (setIntegral_nonneg (Set.toFinite S).measurableSet fun G _ ↦ hf_nn G).trans hset
  · have hm_pos : 0 < μ.real S := by
      rw [measureReal_def]; exact ENNReal.toReal_pos h0 (measure_ne_top μ S)
    have hmul : μ.real S * ∫ G, f G ∂(μ[| S]) = ∫ G in S, f G ∂μ := by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
    exact (mul_le_mul_of_nonneg_right hmeas (integral_nonneg hf_nn)).trans (hmul.le.trans hset)

lemma condExp_symm_upper_factor {Ku x : ℝ} (hKu : 0 ≤ Ku) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - (1 / 2) * x)⁻¹ * (1 + Ku * x) ≤ 1 + (2 * Ku + 1) * x := by
  have h12 : 0 < 1 - (1 / 2) * x := by linarith
  have hinv : (1 - (1 / 2) * x)⁻¹ ≤ 1 + x := by
    rw [inv_le_iff_one_le_mul₀ h12]; nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hmul := mul_le_mul hinv le_rfl (by positivity : 0 ≤ 1 + Ku * x) (by positivity)
  have hsq : x ^ 2 ≤ x := by nlinarith
  nlinarith

lemma condExp_symm_lower_factor {Kb x : ℝ} (hKb : 0 ≤ Kb) (hx0 : 0 ≤ x) :
    1 - (Kb + 1 / 2) * x ≤ (1 - Kb * x) / (1 + (1 / 2) * x) := by
  rw [le_div_iff₀ (by positivity : 0 < 1 + (1 / 2) * x)]
  nlinarith [sq_nonneg x]

lemma pow_expectedAdjMatrix_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (p : Sym2 V → unitInterval) :
    ∀ (t : ℕ) (u v : V), 0 ≤ (expectedAdjMatrix p ^ t) u v
  | 0, u, v => by
      rw [pow_zero]
      by_cases h : u = v <;> simp [Matrix.one_apply, h]
  | t + 1, u, v => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦
        mul_nonneg (pow_expectedAdjMatrix_nonneg p t u w) (expectedAdjMatrix_nonneg p w v)

lemma expectedAdjMatrix_pow_lb_all {V : ℕ → Type*} [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] {p : ∀ n, Sym2 (V n) → unitInterval}
    {c_e c_nb : ℝ} (hc_e : 0 < c_e) (hc_nb : 0 < c_nb)
    (hcard_pos : ∀ᶠ n in atTop, 0 < Fintype.card (V n))
    (hpos_edge : ∀ᶠ n in atTop, ∀ u v : V n, 0 < expectedAdjMatrix (p n) u v →
      c_e * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ) ≤ expectedAdjMatrix (p n) u v)
    (hno_bn : ∀ᶠ n in atTop, ∀ u v : V n,
      0 < (expectedAdjMatrix (p n) ^ 2) u v →
      c_nb * (Fintype.card (V n) : ℝ) ≤
        ((Finset.univ.filter fun k : V n ↦
          k ≠ u ∧ k ≠ v ∧ 0 < expectedAdjMatrix (p n) u k ∧
            0 < expectedAdjMatrix (p n) k v).card : ℝ)) :
    ∀ (r : ℕ), 1 ≤ r → ∃ c₀ > 0, ∀ᶠ n in atTop, ∀ i j : V n,
      0 < (expectedAdjMatrix (p n) ^ r) i j →
      c₀ * (expectedMeanDegree (p n)) ^ r / (Fintype.card (V n) : ℝ) ≤
        (expectedAdjMatrix (p n) ^ r) i j
  | 0, hr => absurd hr (by omega)
  | 1, _ => by
    refine ⟨c_e, hc_e, hpos_edge.mono fun n hn i j hij ↦ ?_⟩
    simpa only [pow_one] using hn i j (by simpa only [pow_one] using hij)
  | r + 2, _ => by
    obtain ⟨c_r, hc_r, hIH⟩ := expectedAdjMatrix_pow_lb_all hc_e hc_nb hcard_pos
      hpos_edge hno_bn (r + 1) (Nat.le_add_left 1 r)
    refine ⟨c_nb * (c_e * c_r), by positivity, ?_⟩
    filter_upwards [hcard_pos, hpos_edge, hno_bn, hIH] with
      n hn_pos hpe hnb hr_ev i j hij
    have hd : 0 ≤ expectedMeanDegree (p n) := by
      rw [expectedMeanDegree_def]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun v _ ↦ expectedDegreeVec_nonneg (p n) v)
    have hnR_pos : (0 : ℝ) < (Fintype.card (V n) : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsplit : (expectedAdjMatrix (p n) ^ (r + 2)) i j =
        ∑ z : V n, (expectedAdjMatrix (p n) ^ 2) i z * (expectedAdjMatrix (p n) ^ r) z j := by
      rw [show r + 2 = 2 + r by omega, pow_add, Matrix.mul_apply]
    have hpos_z : ∃ z : V n,
        0 < (expectedAdjMatrix (p n) ^ 2) i z * (expectedAdjMatrix (p n) ^ r) z j := by
      by_contra! hle
      have hle_sum : (expectedAdjMatrix (p n) ^ (r + 2)) i j ≤ 0 := by
        rw [hsplit]
        exact Finset.sum_nonpos fun z _ ↦ hle z
      exact absurd hij (not_lt.mpr hle_sum)
    obtain ⟨z, hz⟩ := hpos_z
    have hz2_nn : 0 ≤ (expectedAdjMatrix (p n) ^ 2) i z :=
      pow_expectedAdjMatrix_nonneg (p n) 2 i z
    have hzr_nn : 0 ≤ (expectedAdjMatrix (p n) ^ r) z j :=
      pow_expectedAdjMatrix_nonneg (p n) r z j
    have hz2_pos : 0 < (expectedAdjMatrix (p n) ^ 2) i z := by
      by_contra! hle
      have h0 : (expectedAdjMatrix (p n) ^ 2) i z = 0 := le_antisymm hle hz2_nn
      simp [h0] at hz
    have hzr_pos : 0 < (expectedAdjMatrix (p n) ^ r) z j := by
      by_contra! hle
      have h0 : (expectedAdjMatrix (p n) ^ r) z j = 0 := le_antisymm hle hzr_nn
      simp [h0] at hz
    let S : Finset (V n) := Finset.univ.filter fun k : V n ↦
      k ≠ i ∧ k ≠ z ∧ 0 < expectedAdjMatrix (p n) i k ∧ 0 < expectedAdjMatrix (p n) k z
    have hcard_le : c_nb * (Fintype.card (V n) : ℝ) ≤ (S.card : ℝ) := hnb i z hz2_pos
    have hterm_nn : ∀ k : V n, 0 ≤ expectedAdjMatrix (p n) i k *
        (expectedAdjMatrix (p n) ^ (r + 1)) k j := fun k ↦
      mul_nonneg (expectedAdjMatrix_nonneg (p n) i k)
        (pow_expectedAdjMatrix_nonneg (p n) (r + 1) k j)
    have hsum_ge : ∑ k ∈ S, expectedAdjMatrix (p n) i k *
        (expectedAdjMatrix (p n) ^ (r + 1)) k j ≤
        (expectedAdjMatrix (p n) ^ (r + 2)) i j := by
      conv_rhs => rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
    have hstep : ∀ k ∈ S,
        (c_e * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) *
          (c_r * expectedMeanDegree (p n) ^ (r + 1) / (Fintype.card (V n) : ℝ)) ≤
        expectedAdjMatrix (p n) i k * (expectedAdjMatrix (p n) ^ (r + 1)) k j := by
      intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨_, _, hk1, hkz⟩
      have hkr_pos : 0 < (expectedAdjMatrix (p n) ^ (r + 1)) k j := by
        have hmul_pos : 0 < expectedAdjMatrix (p n) k z * (expectedAdjMatrix (p n) ^ r) z j :=
          mul_pos hkz hzr_pos
        have hle_sum : expectedAdjMatrix (p n) k z * (expectedAdjMatrix (p n) ^ r) z j ≤
            (expectedAdjMatrix (p n) ^ (r + 1)) k j := by
          rw [pow_succ', Matrix.mul_apply]
          exact Finset.single_le_sum (fun w _ ↦
            mul_nonneg (expectedAdjMatrix_nonneg (p n) k w)
              (pow_expectedAdjMatrix_nonneg (p n) r w j)) (Finset.mem_univ z)
        exact lt_of_lt_of_le hmul_pos hle_sum
      exact mul_le_mul (hpe i k hk1) (hr_ev k j hkr_pos) (by positivity) (by positivity)
    have hsum_const := (Finset.sum_le_sum hstep).trans hsum_ge
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_const
    have hmul_le := mul_le_mul_of_nonneg_right hcard_le (by positivity :
      0 ≤ (c_e * expectedMeanDegree (p n) / (Fintype.card (V n) : ℝ)) *
        (c_r * expectedMeanDegree (p n) ^ (r + 1) / (Fintype.card (V n) : ℝ)))
    refine le_trans ?_ (hmul_le.trans hsum_const)
    have hne : (Fintype.card (V n) : ℝ) ≠ 0 := hnR_pos.ne'
    rw [pow_succ']
    field_simp [hne]
    ring_nf
    exact le_rfl

end Papers.arxiv_2508_17822
