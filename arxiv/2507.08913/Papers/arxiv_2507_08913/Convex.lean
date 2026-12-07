module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi He, Peiran Yu, Ziyi Chen, Heng Huang,
   "Revisiting Convergence: Shuffling Complexity Beyond Lipschitz Smoothness", arXiv:2507.08913
   (v1), https://arxiv.org/abs/2507.08913. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08913.Algorithm
public import Papers.arxiv_2507_08913.Nonconvex

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convex and Non-Strongly Convex Convergence Analysis

Convergence guarantees for shuffling-type gradient methods on non-strongly convex finite-sum
objectives under subquadratic generalized $\ell$-smoothness
(`icml_2025.tex`, `arXiv:2507.08913v1`), formalized under standard
Lean axioms:

- **Per-epoch convex inequality**: `epoch_dist_sq_convex`.
- **Random reshuffling theorem**: `convex_random_reshuffling`.
- **Arbitrary shuffling sharp repair & counterexample**: `ballMaxGradNorm`,
  `le_ballMaxGradNorm`, `convex_arbitrary_shuffling`, and
  `theorem_nonstronglyany_counterexample`.
- **Intended-domain non-vacuity witness**: `convex_hypotheses_nonempty`.

## Main declarations

- `Papers.arxiv_2507_08913.epoch_dist_sq_convex`
- `Papers.arxiv_2507_08913.convex_random_reshuffling`
- `Papers.arxiv_2507_08913.ballMaxGradNorm`
- `Papers.arxiv_2507_08913.ballMaxGradNorm_def`
- `Papers.arxiv_2507_08913.ballMaxGradNorm_nonneg`
- `Papers.arxiv_2507_08913.le_ballMaxGradNorm`
- `Papers.arxiv_2507_08913.convex_arbitrary_shuffling`
- `Papers.arxiv_2507_08913.theorem_nonstronglyany_counterexample`
- `Papers.arxiv_2507_08913.convex_hypotheses_nonempty`

## Source correspondence

From `icml_2025.tex` (`arXiv:2507.08913v1`):
- Equation (12) (`icml_2025.tex:1091-1094`): `epoch_dist_sq_convex`.
- Theorem 4.11 (`icml_2025.tex:421-427`, proof `1084-1126`):
  `convex_random_reshuffling`.
- Theorem 4.12 (`icml_2025.tex:433-439`, proof `1128-1151`):
  `convex_arbitrary_shuffling` (sharp repair) and `theorem_nonstronglyany_counterexample`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2507_08913

/-! ### Private algebraic, calculus, and convexity helpers -/

section Helpers

private lemma sum_range_cast_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_fin_cast_le_sq_div_two (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) n, sum_range_cast_eq]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma sum_range_cast_sq_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_range_sub_cast_sq_aux (m : ℕ) :
    ∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) ^ 2 = ∑ k ∈ Finset.range (m + 1), (k : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m hm =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ (fun k : ℕ ↦ (k : ℝ) ^ 2) (m + 1), ← hm]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [Nat.cast_add]
      · simp

private lemma sum_fin_sub_cast_sq_le_cube_div_three (n : ℕ) :
    ∑ i : Fin n, (if 1 ≤ (i : ℕ) then ((n : ℝ) - (i : ℝ)) ^ 2 else 0) ≤ (n : ℝ) ^ 3 / 3 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ if 1 ≤ i then ((n : ℝ) - (i : ℝ)) ^ 2 else 0) n]
  cases n with
  | zero => simp
  | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.not_le.mpr zero_lt_one, ↓reduceIte, add_zero]
      have hcon : ∑ j ∈ Finset.range m,
          (if 1 ≤ j + 1 then (((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ 2 else 0) =
          ∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Nat.cast_add]
      rw [hcon, sum_range_sub_cast_sq_aux, sum_range_cast_sq_eq]
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℕ) := Nat.one_le_cast.2 (Nat.succ_pos m)
      nlinarith [sq_nonneg ((m + 1 : ℕ) : ℝ)]

private lemma finiteSumObj_eq_objInf_of_isMinOn {d n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {wStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (finiteSumObj f) Set.univ wStar) :
    finiteSumObj f wStar = objInf (finiteSumObj f) := by
  rw [objInf_def]
  exact le_antisymm (le_csInf (Set.range_nonempty _) fun _ ⟨w, hw⟩ ↦ hw ▸ hmin (Set.mem_univ w))
    (csInf_le ⟨finiteSumObj f wStar, fun _ ⟨w, hw⟩ ↦ hw ▸ hmin (Set.mem_univ w)⟩ ⟨wStar, rfl⟩)

private lemma gradient_finiteSumObj_eq_zero_of_isMinOn {d n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (finiteSumObj f) Set.univ wStar) :
    gradient (finiteSumObj f) wStar = 0 := by
  have hfd0 : fderiv ℝ (finiteSumObj f) wStar = 0 :=
    (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  have hfd := (hasGradientAt_finiteSumObj f wStar fun i ↦ hf i wStar).hasFDerivAt.fderiv
  rw [← gradient_finiteSumObj f wStar fun i ↦ hf i wStar, hfd0] at hfd
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by simpa using hfd.symm)

private lemma sum_gradient_perm_eq_zero_of_isMinOn {d n : ℕ} (hn : 1 ≤ n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i : Fin n, Differentiable ℝ (f i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (finiteSumObj f) Set.univ wStar)
    (π : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, gradient (f (π i)) wStar = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have h0 := gradient_finiteSumObj_eq_zero_of_isMinOn hf hmin
  rw [gradient_finiteSumObj f wStar fun i ↦ hf i wStar] at h0
  have hsum0 : ∑ i : Fin n, gradient (f i) wStar = 0 := by
    rw [← smul_inv_smul₀ hn0 (∑ i : Fin n, gradient (f i) wStar), h0, smul_zero]
  simpa using (Equiv.sum_comp π (fun i ↦ gradient (f i) wStar)).trans hsum0

private lemma sum_castLE_eq_neg_tail {E : Type*} [AddCommGroup E] {n : ℕ}
    (g : Fin n → E) (hg : ∑ j : Fin n, g j = 0) (i : Fin n) :
    ∑ j : Fin (i : ℕ), g (Fin.castLE i.isLt.le j) = -∑ j : Fin n, if i ≤ j then g j else 0 := by
  have hmap : Finset.univ.map (Fin.castLEEmb i.isLt.le) =
      Finset.univ.filter (fun j : Fin n ↦ j < i) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, Fin.castLEEmb_apply, true_and,
      Finset.mem_filter, Fin.lt_def]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hj ↦ ⟨⟨j, hj⟩, Fin.ext rfl⟩⟩
  have hcast : (∑ j : Fin (i : ℕ), g (Fin.castLE i.isLt.le j)) =
      ∑ j : Fin n, if j < i then g j else 0 := by
    rw [← Finset.sum_filter, ← hmap, Finset.sum_map]; rfl
  rw [hcast]
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hg
  by_cases hij : j < i
  · simp [hij, not_le.2 hij]
  · simp [hij, not_lt.1 hij]

private lemma convexOn_finiteSumObj {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (finiteSumObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [finiteSumObj_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤
      a * (∑ i : Fin n, f i x) + b * (∑ i : Fin n, f i y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [smul_eq_mul] using (hconv i).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg n))
  linarith

private lemma measurableSet_rrMeasure {T n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (s : Set (Fin T → Equiv.Perm (Fin n))) : MeasurableSet s := by
  classical
  have _ : MeasurableSingletonClass (Fin T → Equiv.Perm (Fin n)) := ⟨fun x ↦ by
    have hx : ({x} : Set (Fin T → Equiv.Perm (Fin n))) = Set.univ.pi fun i ↦ {x i} := by
      ext y; simp [funext_iff]
    rw [hx]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)⟩
  exact s.toFinite.measurableSet

private lemma inv_two_mul_sqrt_le_inv_two {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) :
    1 / (2 * L * Real.sqrt (a + 1)) ≤ 1 / (2 * L) := by
  have hsq : 1 ≤ Real.sqrt (a + 1) := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

end Helpers

/-! ### Per-epoch convex distance contraction and random reshuffling convergence -/

section ConvexRandomReshuffling

/-- Per-epoch squared-distance inequality in the non-strongly convex setting under ball-wise
smoothness and component convexity. -/
theorem epoch_dist_sq_convex {d n : ℕ} {ℓ : ℝ → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hsmooth : ∀ i : Fin n, Optimization.IsBallLSmooth ℓ (f i))
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    {w₀ wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (finiteSumObj f) Set.univ wStar)
    {G' η : ℝ} (hgrad0 : ∀ i : Fin n, ‖gradient (f i) w₀‖ ≤ G')
    (hgradStar : ∀ i : Fin n, ‖gradient (f i) wStar‖ ≤ 2 * G')
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / (2 * ℓ (2 * G'))) (π : Equiv.Perm (Fin n)) :
    ‖shufflingEpoch f η π w₀ n - wStar‖ ^ 2 ≤
      ‖w₀ - wStar‖ ^ 2 - 2 * η * (finiteSumObj f w₀ - finiteSumObj f wStar) +
        (2 * ℓ (2 * G') * η ^ 3 / (n : ℝ) ^ 3) *
          ∑ i : Fin n, if 1 ≤ (i : ℕ) then
            ‖∑ j : Fin n, if i ≤ j then gradient (f (π j)) wStar else 0‖ ^ 2
          else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hG'0 : 0 ≤ G' := (norm_nonneg _).trans (hgrad0 ⟨0, hn⟩)
  set L : ℝ := ℓ (2 * G')
  have hL_pos : 0 < L := (hsmooth ⟨0, hn⟩).pos (by positivity)
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hsmooth i).differentiable
  let w : ℕ → EuclideanSpace ℝ (Fin d) := shufflingEpoch f η π w₀
  let u : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ gradient (f (π i)) (w i)
  let g : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ gradient (f (π i)) wStar
  let uBar : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, u i
  have hg_sum : ∑ i : Fin n, g i = 0 := sum_gradient_perm_eq_zero_of_isMinOn hn hdiff hmin π
  have hexpand : ‖w n - wStar‖ ^ 2 =
      ‖w₀ - wStar‖ ^ 2 - (2 * η / (n : ℝ)) * ∑ i : Fin n, ⟪u i, w₀ - wStar⟫ +
        η ^ 2 * ‖uBar‖ ^ 2 := by
    have hwn_sub : w n - wStar = (w₀ - wStar) - η • uBar := by
      have hsub : w n - w₀ = -(η • uBar) := by
        simpa [w, u, uBar, div_eq_mul_inv, smul_smul] using
          shufflingEpoch_sub_init_eq f η π w₀ le_rfl
      calc w n - wStar = (w₀ - wStar) + (w n - w₀) := by abel
        _ = (w₀ - wStar) - η • uBar := by rw [hsub]; rfl
    rw [hwn_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη0,
      mul_pow]
    have hin : ⟪w₀ - wStar, uBar⟫ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u i, w₀ - wStar⟫ := by
      simp only [uBar, real_inner_smul_right, inner_sum, real_inner_comm (w₀ - wStar)]
    rw [hin]; ring
  have hcomp_bound (i : Fin n) :
      -⟪u i, w₀ - wStar⟫ ≤
        -(f (π i) w₀ - f (π i) wStar) - (2 * L)⁻¹ * ‖u i - g i‖ ^ 2 +
          (L / 2) * ‖w i - w₀‖ ^ 2 := by
    have hrad := norm_shufflingEpoch_sub_le hn hsmooth hgrad0 hη0 hη π i.isLt.le
    have hmem_i : w i ∈ Metric.closedBall w₀ (G' / L) := by
      rwa [Metric.mem_closedBall, dist_eq_norm]
    have hmem_0 : w₀ ∈ Metric.closedBall w₀ (G' / L) :=
      Metric.mem_closedBall_self (div_nonneg hG'0 hL_pos.le)
    have hlip := norm_gradient_shufflingEpoch_sub_le hn hsmooth hgrad0 hη0 hη π i.isLt.le (π i)
    have hu_norm : ‖u i‖ ≤ 2 * G' := by
      have htri : ‖u i‖ ≤ ‖gradient (f (π i)) w₀‖ + ‖u i - gradient (f (π i)) w₀‖ := by
        simpa [add_sub_cancel] using
          norm_add_le (gradient (f (π i)) w₀) (u i - gradient (f (π i)) w₀)
      have hsub_le : ‖u i - gradient (f (π i)) w₀‖ ≤ G' :=
        hlip.trans <| (mul_le_mul_of_nonneg_left hrad hL_pos.le).trans_eq
          (mul_div_cancel₀ _ hL_pos.ne')
      linarith [hgrad0 (π i)]
    have hcoc :=
      (hsmooth (π i)).bregman_cocoercive_of_convex (hconv (π i)) hu_norm (hgradStar (π i))
    have hdesc := (hsmooth (π i)).apply_le_add_inner_add_div_norm_sq (hgrad0 (π i)) hmem_0 hmem_i
    have hsplit : -⟪u i, w₀ - wStar⟫ = -⟪u i, w₀ - w i⟫ + ⟪u i, wStar - w i⟫ := by
      rw [show w₀ - wStar = (w₀ - w i) - (wStar - w i) by abel, inner_sub_right]; ring
    rw [norm_sub_rev] at hdesc; linarith [hcoc, hdesc]
  have havg_bound :
      -(2 * η / (n : ℝ)) * ∑ i : Fin n, ⟪u i, w₀ - wStar⟫ ≤
        -2 * η * (finiteSumObj f w₀ - finiteSumObj f wStar) -
          (η / ((n : ℝ) * L)) * ∑ i : Fin n, ‖u i - g i‖ ^ 2 +
          (η * L / (n : ℝ)) * ∑ i : Fin n, ‖w i - w₀‖ ^ 2 := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcomp_bound i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * η / (n : ℝ))
    rw [Equiv.sum_comp π (fun i ↦ f i w₀), Equiv.sum_comp π (fun i ↦ f i wStar)] at hmul
    refine (by ring : -(2 * η / (n : ℝ)) * _ = (2 * η / (n : ℝ)) * (-_)).trans_le (hmul.trans_eq ?_)
    rw [finiteSumObj_apply, finiteSumObj_apply]; field_simp [hn0, hL_pos.ne']
  have huBar_sq : η ^ 2 * ‖uBar‖ ^ 2 ≤ (η ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖u i - g i‖ ^ 2 := by
    rw [show uBar = (n : ℝ)⁻¹ • ∑ i : Fin n, (u i - g i) by
      simp only [uBar, Finset.sum_sub_distrib, hg_sum, sub_zero],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
    have hcs := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ fun i : Fin n ↦ u i - g i) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin n ↦ ‖u i - g i‖))
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    calc η ^ 2 * (((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, (u i - g i)‖ ^ 2)
        ≤ η ^ 2 * (((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖u i - g i‖ ^ 2)) := by gcongr
      _ = (η ^ 2 / (n : ℝ)) * ∑ i : Fin n, ‖u i - g i‖ ^ 2 := by field_simp [hn0]
  set S_ug : ℝ := ∑ i : Fin n, ‖u i - g i‖ ^ 2
  set S_tail : ℝ :=
    ∑ i : Fin n, if 1 ≤ (i : ℕ) then ‖∑ j : Fin n, if i ≤ j then g j else 0‖ ^ 2 else 0
  have hw_drift :
      ∑ i : Fin n, ‖w i - w₀‖ ^ 2 ≤ η ^ 2 * S_ug + 2 * (η / (n : ℝ)) ^ 2 * S_tail := by
    have hterm (i : Fin n) :
        ‖w i - w₀‖ ^ 2 ≤
          2 * (η / (n : ℝ)) ^ 2 * ((i : ℝ) * S_ug) +
            2 * (η / (n : ℝ)) ^ 2 *
              (if 1 ≤ (i : ℕ) then ‖∑ j : Fin n, if i ≤ j then g j else 0‖ ^ 2 else 0) := by
      by_cases hi : 1 ≤ (i : ℕ)
      · simp only [hi, ↓reduceIte]
        let a : EuclideanSpace ℝ (Fin d) :=
          ∑ j : Fin (i : ℕ), (u (Fin.castLE i.isLt.le j) - g (Fin.castLE i.isLt.le j))
        let b : EuclideanSpace ℝ (Fin d) := ∑ j : Fin n, if i ≤ j then g j else 0
        have hsum_split :
            (∑ j : Fin (i : ℕ), gradient (f (π (Fin.castLE i.isLt.le j))) (w j)) = a - b := by
          have : ∑ j : Fin (i : ℕ), gradient (f (π (Fin.castLE i.isLt.le j))) (w j) =
              a + ∑ j : Fin (i : ℕ), g (Fin.castLE i.isLt.le j) := by
            simp only [a, u, g, Fin.val_castLE, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by abel
          rw [this, sum_castLE_eq_neg_tail g hg_sum i]; abel
        rw [show w i - w₀ = -((η / (n : ℝ)) • (a - b)) by
          simpa [w, hsum_split] using shufflingEpoch_sub_init_eq f η π w₀ i.isLt.le,
          norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hη0 hn_pos.le), mul_pow]
        have hab_sq : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
          nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
        have ha_sq : ‖a‖ ^ 2 ≤ (i : ℝ) * S_ug := by
          have hcs := (pow_le_pow_left₀ (norm_nonneg _)
            (norm_sum_le Finset.univ fun j : Fin (i : ℕ) ↦
              u (Fin.castLE i.isLt.le j) - g (Fin.castLE i.isLt.le j)) 2).trans
            (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
              (f := fun j : Fin (i : ℕ) ↦
                ‖u (Fin.castLE i.isLt.le j) - g (Fin.castLE i.isLt.le j)‖))
          simp only [Finset.card_univ, Fintype.card_fin] at hcs
          have hsub_sum :
              ∑ j : Fin (i : ℕ), ‖u (Fin.castLE i.isLt.le j) - g (Fin.castLE i.isLt.le j)‖ ^ 2 ≤
                S_ug := by
            rw [show (∑ j : Fin (i : ℕ),
                ‖u (Fin.castLE i.isLt.le j) - g (Fin.castLE i.isLt.le j)‖ ^ 2) =
              ∑ j ∈ Finset.univ.map (Fin.castLEEmb i.isLt.le), ‖u j - g j‖ ^ 2 by
                rw [Finset.sum_map]; rfl]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ ↦ sq_nonneg _
          exact hcs.trans (mul_le_mul_of_nonneg_left hsub_sum (Nat.cast_nonneg _))
        have := mul_le_mul_of_nonneg_left (hab_sq.trans (add_le_add
          (mul_le_mul_of_nonneg_left ha_sq (by positivity)) le_rfl)) (sq_nonneg (η / n))
        linarith
      · simp [w, Nat.eq_zero_of_not_pos hi]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib] at hsum
    have hpart2 : (∑ i : Fin n, 2 * (η / (n : ℝ)) ^ 2 *
        (if 1 ≤ (i : ℕ) then ‖∑ j : Fin n, if i ≤ j then g j else 0‖ ^ 2 else 0)) =
        2 * (η / (n : ℝ)) ^ 2 * S_tail := (Finset.mul_sum _ _ _).symm
    have hpart1 : ∑ i : Fin n, 2 * (η / (n : ℝ)) ^ 2 * ((i : ℝ) * S_ug) ≤ η ^ 2 * S_ug := by
      have hS_nn : 0 ≤ S_ug := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [show (∑ i : Fin n, 2 * (η / (n : ℝ)) ^ 2 * ((i : ℝ) * S_ug)) =
        (2 * (η / (n : ℝ)) ^ 2 * ∑ i : Fin n, (i : ℝ)) * S_ug by
          simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum]]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_fin_cast_le_sq_div_two n)
        (by positivity)) hS_nn).trans_eq (by field_simp [hn0])
    linarith [hsum, hpart1, hpart2]
  have hηL : η * L ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hη hL_pos.le).trans_eq (by field_simp [hL_pos.ne'])
  have hcoef : -(η / ((n : ℝ) * L)) + η ^ 2 / (n : ℝ) + (η * L / (n : ℝ)) * η ^ 2 ≤ 0 := by
    rw [show -(η / ((n : ℝ) * L)) + η ^ 2 / (n : ℝ) + (η * L / (n : ℝ)) * η ^ 2 =
      (η / ((n : ℝ) * L)) * (-1 + η * L + (η * L) ^ 2) by field_simp [hn0, hL_pos.ne']]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hη0 (mul_pos hn_pos hL_pos).le)
      (by nlinarith [mul_nonneg hη0 hL_pos.le])
  have hdiff_mul : (-(η / ((n : ℝ) * L)) + η ^ 2 / (n : ℝ) + (η * L / (n : ℝ)) * η ^ 2) * S_ug ≤
      0 := mul_nonpos_of_nonpos_of_nonneg hcoef (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hw_drift_mul :
      (η * L / (n : ℝ)) * ∑ i : Fin n, ‖w i - w₀‖ ^ 2 ≤
        (η * L / (n : ℝ)) * η ^ 2 * S_ug + (2 * L * η ^ 3 / (n : ℝ) ^ 3) * S_tail :=
    (mul_le_mul_of_nonneg_left hw_drift (div_nonneg (mul_nonneg hη0 hL_pos.le) hn_pos.le)).trans_eq
      (by field_simp [hn0])
  linarith [hexpand, havg_bound, huBar_sq, hw_drift_mul, hdiff_mul]

/-- High-probability convergence of random reshuffling for non-strongly convex finite-sum
objectives under subquadratic smoothness and affine bounded gradient variance. -/
theorem convex_random_reshuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ δ ε η : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ wStar : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hmin : IsMinOn (finiteSumObj f) Set.univ wStar)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hδ : 0 < δ ∧ δ < 1) (hε : 0 < ε) (hT_pos : 0 < T) (hη_pos : 0 < η)
    (hη_ub1 : η ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
        Real.sqrt (2 * (n : ℝ)) * σ)) * Real.sqrt (A / (n : ℝ) + 1)))
    (hη_ub2 : (T : ℝ) * η ^ 3 ≤
      (n : ℝ) * (finiteSumObj f w₀ - objInf (finiteSumObj f)) /
        (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
          Optimization.gradSublevelSup ℓ (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
          Real.sqrt (2 * (n : ℝ)) * σ)) ^ 2 * σ ^ 2))
    (hη_ub3 : 2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ) +
        Real.sqrt (2 * (n : ℝ)) * σ)) * (T : ℝ) *
        ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) wStar‖ ^ 2) * η ^ 3 ≤
      3 * (n : ℝ) * ‖w₀ - wStar‖ ^ 2)
    (hT_lb : 4 * ‖w₀ - wStar‖ ^ 2 / (η * δ * ε) ≤ (T : ℝ)) :
    1 - δ ≤ (rrMeasure T n).real {πSeq |
      let π := fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
      (∀ t : Fin T, ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) π w₀ t)‖ ≤
        Optimization.gradSublevelSup ℓ
          (4 * (finiteSumObj f w₀ - objInf (finiteSumObj f)) / δ)) ∧
      finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, shufflingIterate f (fun _ ↦ η) π w₀ t) -
        objInf (finiteSumObj f) ≤ ε} := by
  set Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
  set H := 4 * Δ₁ / δ
  set G := Optimization.gradSublevelSup ℓ H
  set G' := Real.sqrt (2 * (1 + (n : ℝ) * A)) * G + Real.sqrt (2 * (n : ℝ)) * σ
  set L := ℓ (2 * G')
  set σStarSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) wStar‖ ^ 2
  have hδ0 : 0 < δ := hδ.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hT_real : (0 : ℝ) < T := Nat.cast_pos.2 hT_pos
  have hA := hvar.pos_A.le
  have hσ := hvar.pos_sigma
  have hG0 : 0 ≤ G := Optimization.gradSublevelSup_nonneg ℓ H
  have hG'0 : 0 ≤ G' := by positivity
  have hL_pos : 0 < L := hsmooth.subquadratic.pos (by positivity)
  have hΔ₁_pos : 0 < Δ₁ :=
    (mul_pos_iff_of_pos_left hn_pos).1
      ((div_pos_iff_of_pos_right (by positivity)).1
        ((by positivity : 0 < (T : ℝ) * η ^ 3).trans_le hη_ub2))
  have hH_pos : 0 < H := by positivity
  have hη_cub_sum : ∑ _ : Fin T, η ^ 3 ≤ (n : ℝ) * Δ₁ / (L ^ 2 * σ ^ 2) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hη_ub2
  have hprob_esc := prob_escape_le hn hlow hsmooth hvar hδ0 hH_pos le_rfl
    (fun _ _ ↦ ⟨hη_pos.le, hη_ub1⟩) hη_cub_sum
  have hη_half : η ≤ 1 / (2 * L) :=
    hη_ub1.trans (inv_two_mul_sqrt_le_inv_two hL_pos (div_nonneg hA hn_pos.le))
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) := fun i ↦ (hsmooth.comp_smooth i).differentiable
  have hgrad_star : ∀ i : Fin n, ‖gradient (f i) wStar‖ ≤ 2 * G' := fun i ↦ by
    have hb := norm_component_grad_le hn hvar wStar i
    rw [gradient_finiteSumObj_eq_zero_of_isMinOn hdiff hmin, norm_zero, mul_zero, zero_add] at hb
    dsimp only [G'] at *
    linarith [mul_nonneg (Real.sqrt_nonneg (2 * (1 + (n : ℝ) * A))) hG0]
  let P : (Fin T → Equiv.Perm (Fin n)) → ℕ → Equiv.Perm (Fin n) :=
    fun πSeq k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
  let τ (πSeq : Fin T → Equiv.Perm (Fin n)) : ℕ := escapeTime f (fun _ ↦ η) (P πSeq) w₀ T H
  let W (πSeq : Fin T → Equiv.Perm (Fin n)) (s : ℕ) : EuclideanSpace ℝ (Fin d) :=
    shufflingIterate f (fun _ ↦ η) (P πSeq) w₀ s
  let tailSum (σp : Equiv.Perm (Fin n)) (_ : EuclideanSpace ℝ (Fin d)) : ℝ :=
    ∑ i : Fin n, if 1 ≤ (i : ℕ) then
      ‖∑ j : Fin n, if i ≤ j then gradient (f (σp j)) wStar else 0‖ ^ 2 else 0
  let N (s : ℕ) (πSeq : Fin T → Equiv.Perm (Fin n)) : ℝ :=
    if s ≤ τ πSeq then ‖W πSeq s - wStar‖ ^ 2 else 0
  have hF_star : finiteSumObj f wStar = objInf (finiteSumObj f) :=
    finiteSumObj_eq_objInf_of_isMinOn hmin
  have hpt (πSeq : Fin T → Equiv.Perm (Fin n)) (t : Fin T) :
      (if (t : ℕ) < τ πSeq then 2 * η * (finiteSumObj f (W πSeq t) - objInf (finiteSumObj f))
        else 0) ≤
      (N t πSeq - N (t + 1) πSeq) +
        (if (t : ℕ) < τ πSeq then (2 * L * η ^ 3 / (n : ℝ) ^ 3) * tailSum (πSeq t) (W πSeq t)
          else 0) := by
    by_cases ht : (t : ℕ) < τ πSeq
    · have ht1 : (t : ℕ) + 1 ≤ τ πSeq := ht
      simp only [ht, ↓reduceIte, N, ht.le, ht1]
      have hed := epoch_dist_sq_convex hn hsmooth.comp_smooth hconv hmin
        (norm_component_grad_le_of_lt_escapeTime hn hlow hsmooth hvar ht) hgrad_star
        hη_pos.le hη_half (πSeq t)
      have hW_succ : W πSeq ((t : ℕ) + 1) = shufflingEpoch f η (πSeq t) (W πSeq t) n := by
        simp [W, P, t.isLt]
      rw [hW_succ, hF_star] at *; dsimp only [tailSum]; linarith
    · have hnot1 : ¬ ((t : ℕ) + 1 ≤ τ πSeq) := by omega
      have hNt_nn : 0 ≤ N t πSeq := by dsimp only [N]; split_ifs <;> positivity
      simp only [ht, ↓reduceIte, N, hnot1, sub_zero, add_zero]; exact hNt_nn
  have hsum_pt (πSeq : Fin T → Equiv.Perm (Fin n)) :
      (∑ t : Fin T, if (t : ℕ) < τ πSeq then
          2 * η * (finiteSumObj f (W πSeq t) - objInf (finiteSumObj f)) else 0) ≤
        ‖w₀ - wStar‖ ^ 2 +
          ∑ t : Fin T, if (t : ℕ) < τ πSeq then
            (2 * L * η ^ 3 / (n : ℝ) ^ 3) * tailSum (πSeq t) (W πSeq t) else 0 := by
    have h1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hpt πSeq t
    rw [Finset.sum_add_distrib] at h1
    have htel : (∑ t : Fin T, (N t πSeq - N (t + 1) πSeq)) ≤ ‖w₀ - wStar‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ N t πSeq - N (t + 1) πSeq) T]
      have hneg : ∑ t ∈ Finset.range T, (N t πSeq - N (t + 1) πSeq) =
          -∑ t ∈ Finset.range T, (N (t + 1) πSeq - N t πSeq) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hneg, Finset.sum_range_sub (fun t ↦ N t πSeq) T]
      have hN0 : N 0 πSeq = ‖w₀ - wStar‖ ^ 2 := by simp [N, W]
      have hNT : 0 ≤ N T πSeq := by dsimp only [N]; split_ifs <;> positivity
      linarith
    linarith
  have htail_exp (t : Fin T) :
      ∫ πSeq : Fin T → Equiv.Perm (Fin n),
        (if (t : ℕ) < τ πSeq then tailSum (πSeq t) (W πSeq t) else 0) ∂(rrMeasure T n) ≤
      (n : ℝ) ^ 2 / 3 * σStarSq := by
    have hcond := integral_ite_lt_escapeTime_eq f (fun _ ↦ η) w₀ H t tailSum
    change _ = ∫ πSeq, (if (t : ℕ) < τ πSeq then
      ∫ σp, tailSum σp (W πSeq t) ∂(Equiv.Perm.uniformMeasure (Fin n)) else 0)
        ∂(rrMeasure T n) at hcond
    rw [hcond]
    have hsum0 : ∑ i : Fin n, gradient (f i) wStar = 0 := by
      simpa using sum_gradient_perm_eq_zero_of_isMinOn hn hdiff hmin 1
    have hint_tail :=
      Equiv.Perm.integral_sum_tail_sq hn (v := fun i ↦ gradient (f i) wStar) hsum0
    have hint_le (w : EuclideanSpace ℝ (Fin d)) :
        (∫ σp, tailSum σp w ∂(Equiv.Perm.uniformMeasure (Fin n))) ≤ (n : ℝ) ^ 2 / 3 * σStarSq := by
      change (∫ σp, ∑ i : Fin n, if 1 ≤ (i : ℕ) then
        ‖∑ j : Fin n, if i ≤ j then gradient (f (σp j)) wStar else 0‖ ^ 2 else 0
        ∂(Equiv.Perm.uniformMeasure (Fin n))) ≤ _
      rw [hint_tail]
      have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).2 hn]
      have hσ_nn : 0 ≤ σStarSq := by positivity
      exact (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn1 hn_pos.le) (by norm_num))
        hσ_nn).trans_eq (by ring)
    rw [show (n : ℝ) ^ 2 / 3 * σStarSq =
      ∫ _ : Fin T → Equiv.Perm (Fin n), (n : ℝ) ^ 2 / 3 * σStarSq ∂(rrMeasure T n) by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]]
    refine integral_mono (integrable_rrMeasure _) (integrable_const _) fun πSeq ↦ ?_
    split_ifs <;> [exact hint_le (W πSeq t); positivity]
  have hsum_exp :
      2 * η * ∫ πSeq : Fin T → Equiv.Perm (Fin n),
        (∑ t : Fin T, if (t : ℕ) < τ πSeq then
          finiteSumObj f (W πSeq t) - objInf (finiteSumObj f) else 0) ∂(rrMeasure T n) ≤
      2 * ‖w₀ - wStar‖ ^ 2 := by
    have hm := integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) hsum_pt
    rw [integral_add (integrable_const _) (integrable_rrMeasure _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _,
      integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _] at hm
    have hpull :
        (∑ t : Fin T, ∫ πSeq, (if (t : ℕ) < τ πSeq then
          (2 * L * η ^ 3 / (n : ℝ) ^ 3) * tailSum (πSeq t) (W πSeq t) else 0) ∂(rrMeasure T n)) ≤
        (2 * L * η ^ 3 / (n : ℝ) ^ 3) * ((T : ℝ) * ((n : ℝ) ^ 2 / 3 * σStarSq)) := by
      calc _ ≤ ∑ _ : Fin T, (2 * L * η ^ 3 / (n : ℝ) ^ 3) * ((n : ℝ) ^ 2 / 3 * σStarSq) :=
            Finset.sum_le_sum fun t _ ↦ by
              rw [show (fun πSeq : Fin T → Equiv.Perm (Fin n) ↦ if (t : ℕ) < τ πSeq then
                  (2 * L * η ^ 3 / (n : ℝ) ^ 3) * tailSum (πSeq t) (W πSeq t) else 0) =
                fun πSeq ↦ (2 * L * η ^ 3 / (n : ℝ) ^ 3) *
                  (if (t : ℕ) < τ πSeq then tailSum (πSeq t) (W πSeq t) else 0) by
                ext πSeq; split_ifs <;> ring, integral_const_mul]
              exact mul_le_mul_of_nonneg_left (htail_exp t) (by positivity)
        _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : (2 * L * η ^ 3 / (n : ℝ) ^ 3) * ((T : ℝ) * ((n : ℝ) ^ 2 / 3 * σStarSq)) ≤
        ‖w₀ - wStar‖ ^ 2 := by
      rw [show (2 * L * η ^ 3 / (n : ℝ) ^ 3) * ((T : ℝ) * ((n : ℝ) ^ 2 / 3 * σStarSq)) =
        (2 * L * (T : ℝ) * σStarSq * η ^ 3) / (3 * (n : ℝ)) by field_simp [hn0],
        div_le_iff₀ (by positivity)]; linarith [hη_ub3]
    have hlhs_eq :
        2 * η * ∫ πSeq, (∑ t : Fin T, if (t : ℕ) < τ πSeq then
            finiteSumObj f (W πSeq t) - objInf (finiteSumObj f) else 0) ∂(rrMeasure T n) =
        ∑ t : Fin T, ∫ πSeq, (if (t : ℕ) < τ πSeq then
            2 * η * (finiteSumObj f (W πSeq t) - objInf (finiteSumObj f)) else 0)
          ∂(rrMeasure T n) := by
      rw [← integral_const_mul, ← integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _]
      refine integral_congr_ae (Eventually.of_forall fun πSeq ↦ ?_)
      dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    linarith [hlhs_eq, hm, hpull, h2]
  let Z : (Fin T → Equiv.Perm (Fin n)) → ℝ := fun πSeq ↦
    if τ πSeq = T then
      finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) - objInf (finiteSumObj f) else 0
  have hZ_nonneg : 0 ≤ᵐ[rrMeasure T n] Z := Eventually.of_forall fun πSeq ↦ by
    dsimp only [Z]; split_ifs <;> [exact sub_nonneg.2 (objInf_le hlow _); exact le_rfl]
  have hZ_bound (πSeq : Fin T → Equiv.Perm (Fin n)) :
      (T : ℝ) * Z πSeq ≤
        ∑ t : Fin T, if (t : ℕ) < τ πSeq then
          finiteSumObj f (W πSeq t) - objInf (finiteSumObj f) else 0 := by
    by_cases hτ : τ πSeq = T
    · have hjensen : finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) ≤
          (T : ℝ)⁻¹ * ∑ t : Fin T, finiteSumObj f (W πSeq t) := by
        simpa [Finset.smul_sum, Finset.mul_sum, smul_eq_mul] using
          (convexOn_finiteSumObj hconv).map_sum_le (t := Finset.univ)
            (w := fun _ : Fin T ↦ (T : ℝ)⁻¹)
            (p := fun t : Fin T ↦ W πSeq t) (fun _ _ ↦ inv_nonneg.2 hT_real.le)
            (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hT_real.ne'])
            (fun _ _ ↦ Set.mem_univ _)
      have hsum_ite :
          (∑ t : Fin T, if (t : ℕ) < τ πSeq then
              finiteSumObj f (W πSeq t) - objInf (finiteSumObj f) else 0) =
            (∑ t : Fin T, finiteSumObj f (W πSeq t)) - (T : ℝ) * objInf (finiteSumObj f) := by
        rw [show (∑ t : Fin T, if (t : ℕ) < τ πSeq then
              finiteSumObj f (W πSeq t) - objInf (finiteSumObj f) else 0) =
            ∑ t : Fin T, (finiteSumObj f (W πSeq t) - objInf (finiteSumObj f)) from
              Finset.sum_congr rfl fun t _ ↦ by simp only [hτ, t.isLt, ↓reduceIte],
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_left hjensen hT_real.le
      rw [← mul_assoc, mul_inv_cancel₀ hT_real.ne', one_mul] at hmul
      rw [hsum_ite]; dsimp only [Z]; simp only [hτ, ↓reduceIte]; linarith
    · dsimp only [Z]; simp only [hτ, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact sub_nonneg.2 (objInf_le hlow _); rfl]
  have hEZ_le : ∫ πSeq, Z πSeq ∂(rrMeasure T n) ≤ ‖w₀ - wStar‖ ^ 2 / (η * (T : ℝ)) := by
    have hmul_int : (T : ℝ) * ∫ πSeq, Z πSeq ∂(rrMeasure T n) ≤ ‖w₀ - wStar‖ ^ 2 / η := by
      rw [← integral_const_mul]
      exact (integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) hZ_bound).trans
        ((le_div_iff₀ hη_pos).2 (by linarith))
    rw [le_div_iff₀ (mul_pos hη_pos hT_real)]; linarith [(le_div_iff₀ hη_pos).1 hmul_int]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hZ_nonneg (integrable_rrMeasure Z) ε
  have hprob_bad2 :
      (rrMeasure T n).real
        {πSeq | τ πSeq = T ∧
          ε < finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) - objInf (finiteSumObj f)} ≤
        δ / 2 := by
    have hbad2_sub :
        {πSeq : Fin T → Equiv.Perm (Fin n) |
          τ πSeq = T ∧
            ε < finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) - objInf (finiteSumObj f)} ⊆
          {πSeq | ε ≤ Z πSeq} := fun πSeq ⟨hτ, hgt⟩ ↦ by
      change ε ≤ Z πSeq; dsimp only [Z]; simp only [hτ, ↓reduceIte]; exact hgt.le
    have hm3 : (‖w₀ - wStar‖ ^ 2 / (η * (T : ℝ))) / ε ≤ δ / 4 := by
      have hT_mul : 4 * ‖w₀ - wStar‖ ^ 2 ≤ (T : ℝ) * (η * δ * ε) :=
        (div_le_iff₀ (by positivity)).1 hT_lb
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc _ ≤ (rrMeasure T n).real {πSeq | ε ≤ Z πSeq} :=
            measureReal_mono hbad2_sub (measure_ne_top (rrMeasure T n) _)
      _ ≤ (∫ πSeq, Z πSeq ∂(rrMeasure T n)) / ε := (le_div_iff₀ hε).2 (by linarith)
      _ ≤ (‖w₀ - wStar‖ ^ 2 / (η * (T : ℝ))) / ε := div_le_div_of_nonneg_right hEZ_le hε.le
      _ ≤ δ / 4 := hm3
      _ ≤ δ / 2 := by linarith
  let Egood : Set (Fin T → Equiv.Perm (Fin n)) :=
    {πSeq | (∀ t : Fin T, ‖gradient (finiteSumObj f) (W πSeq t)‖ ≤ G) ∧
      finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) - objInf (finiteSumObj f) ≤ ε}
  have hcompl_sub : Egoodᶜ ⊆ {πSeq | τ πSeq < T} ∪
      {πSeq | τ πSeq = T ∧
        ε < finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) - objInf (finiteSumObj f)} := by
    intro πSeq hnot
    by_cases hlt : τ πSeq < T
    · exact Or.inl hlt
    · right
      have hτ_eq := le_antisymm (escapeTime_le f (fun _ ↦ η) (P πSeq) w₀ T H) (not_lt.1 hlt)
      refine ⟨hτ_eq, ?_⟩; by_contra! hle
      exact hnot ⟨fun t ↦ norm_gradient_finiteSumObj_le_of_lt_escapeTime hlow hsmooth
        (Nat.lt_of_lt_of_eq t.isLt hτ_eq.symm), hle⟩
  have hcompl_le : (rrMeasure T n).real Egoodᶜ ≤ δ := by
    have h1 := measureReal_mono hcompl_sub (measure_ne_top (rrMeasure T n) _)
    have h2 := measureReal_union_le {πSeq | τ πSeq < T}
      {πSeq | τ πSeq = T ∧
        ε < finiteSumObj f ((T : ℝ)⁻¹ • ∑ t : Fin T, W πSeq t) - objInf (finiteSumObj f)}
      (μ := rrMeasure T n)
    linarith [h1, h2, hprob_esc, hprob_bad2]
  have hcompl_eq : (rrMeasure T n).real Egoodᶜ = 1 - (rrMeasure T n).real Egood := by
    rw [measureReal_compl (measurableSet_rrMeasure Egood), probReal_univ]
  change 1 - δ ≤ (rrMeasure T n).real Egood; linarith [hcompl_le, hcompl_eq]

end ConvexRandomReshuffling

/-! ### Arbitrary shuffling on closed balls -/

section ConvexArbitraryShuffling

/-- Maximum component gradient norm on the closed ball centered at `wStar` of radius
`‖w₀ - wStar‖`. -/
noncomputable def ballMaxGradNorm {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ wStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ w, ‖w - wStar‖ ≤ ‖w₀ - wStar‖ ∧ ∃ i : Fin n, r = ‖gradient (f i) w‖}

/-- Definitional unfolding of `ballMaxGradNorm`. -/
theorem ballMaxGradNorm_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ wStar : EuclideanSpace ℝ (Fin d)) :
    ballMaxGradNorm f w₀ wStar =
      sSup {r : ℝ | ∃ w, ‖w - wStar‖ ≤ ‖w₀ - wStar‖ ∧ ∃ i : Fin n, r = ‖gradient (f i) w‖} := by
  rfl

/-- Nonnegativity of `ballMaxGradNorm`. -/
theorem ballMaxGradNorm_nonneg {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ wStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ballMaxGradNorm f w₀ wStar := by
  rw [ballMaxGradNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Pointwise component gradient bound on `Metric.closedBall wStar ‖w₀ - wStar‖` via
compactness when each component gradient is continuous. -/
theorem le_ballMaxGradNorm {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcont : ∀ i : Fin n, Continuous (gradient (f i)))
    {w₀ wStar w : EuclideanSpace ℝ (Fin d)} (hw : ‖w - wStar‖ ≤ ‖w₀ - wStar‖) (i : Fin n) :
    ‖gradient (f i) w‖ ≤ ballMaxGradNorm f w₀ wStar := by
  rw [ballMaxGradNorm_def]
  have hcomp_bdd : ∀ j : Fin n, ∃ M : ℝ,
      ∀ u ∈ Metric.closedBall wStar ‖w₀ - wStar‖, ‖gradient (f j) u‖ ≤ M := fun j ↦ by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall wStar ‖w₀ - wStar‖).image (hcont j).norm).bddAbove
    exact ⟨M, fun u hu ↦ hM ⟨u, hu, rfl⟩⟩
  choose M hM using hcomp_bdd
  refine le_csSup ⟨∑ j : Fin n, max (M j) 0, ?_⟩ ⟨w, hw, i, rfl⟩
  rintro _ ⟨u, hu, j, rfl⟩
  exact (hM j u (by rwa [Metric.mem_closedBall, dist_eq_norm])).trans
    ((le_max_left _ 0).trans (Finset.single_le_sum (fun k _ ↦ le_max_right (M k) 0)
      (Finset.mem_univ j)))

/-- Sharp repair of arbitrary-shuffling convergence for non-strongly convex objectives: using the
closed ball `Metric.closedBall wStar ‖w₀ - wStar‖` and adding the smoothness stepsize bound
`η ≤ 1 / (2 * L)`, any permutation sequence produces an iterate `t : Fin T` with
`F(w_t) - F^* ≤ ε` and all preceding gradient norms bounded by `ballMaxGradNorm f w₀ wStar`. -/
theorem convex_arbitrary_shuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {ε η : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ wStar : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hmin : IsMinOn (finiteSumObj f) Set.univ wStar)
    (hε : 0 < ε) (hT_pos : 0 < T) (hη_pos : 0 < η)
    (hη_L : η ≤ 1 / (2 * ℓ (2 * ballMaxGradNorm f w₀ wStar)))
    (hη_eps : η * ballMaxGradNorm f w₀ wStar ≤
      Real.sqrt (3 * ε / (2 * ℓ (2 * ballMaxGradNorm f w₀ wStar))))
    (hT_lb : ‖w₀ - wStar‖ ^ 2 / (η * ε) ≤ (T : ℝ))
    (πSeq : ℕ → Equiv.Perm (Fin n)) :
    ∃ t : Fin T,
      (∀ s ≤ (t : ℕ), ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) πSeq w₀ s)‖ ≤
        ballMaxGradNorm f w₀ wStar) ∧
      finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) - objInf (finiteSumObj f) ≤ ε := by
  classical
  set G' := ballMaxGradNorm f w₀ wStar
  set L := ℓ (2 * G')
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hG'0 : 0 ≤ G' := ballMaxGradNorm_nonneg f w₀ wStar
  have hL_pos : 0 < L := hsmooth.subquadratic.pos (by positivity)
  have hcont : ∀ i : Fin n, Continuous (gradient (f i)) :=
    fun i ↦ (hsmooth.comp_smooth i).continuous_gradient
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) :=
    fun i ↦ (hsmooth.comp_smooth i).differentiable
  have hgradStar_le : ∀ i : Fin n, ‖gradient (f i) wStar‖ ≤ G' := fun i ↦
    le_ballMaxGradNorm hcont (w₀ := w₀) (w := wStar) (by simp) i
  have hF_star : finiteSumObj f wStar = objInf (finiteSumObj f) :=
    finiteSumObj_eq_objInf_of_isMinOn hmin
  have hη_eps_sq : (2 / 3 : ℝ) * L * η ^ 3 * G' ^ 2 ≤ η * ε := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hG'0) hη_eps 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (2 / 3 : ℝ) * L * η)
    have hrhs : (2 / 3 : ℝ) * L * η * (3 * ε / (2 * L)) = η * ε := by field_simp [hL_pos.ne']
    linarith
  let w : ℕ → EuclideanSpace ℝ (Fin d) := shufflingIterate f (fun _ ↦ η) πSeq w₀
  have hstep (s : ℕ) (hs_ball : ‖w s - wStar‖ ≤ ‖w₀ - wStar‖) :
      ‖w (s + 1) - wStar‖ ^ 2 ≤
        ‖w s - wStar‖ ^ 2 - 2 * η * (finiteSumObj f (w s) - objInf (finiteSumObj f)) + η * ε := by
    have hed := epoch_dist_sq_convex hn hsmooth.comp_smooth hconv hmin
      (fun i ↦ le_ballMaxGradNorm hcont hs_ball i)
      (fun i ↦ (hgradStar_le i).trans (by linarith)) hη_pos.le hη_L (πSeq s)
    rw [show w (s + 1) = shufflingEpoch f η (πSeq s) (w s) n by simp [w], hF_star] at *
    have htail_le :
        (∑ i : Fin n, if 1 ≤ (i : ℕ) then
          ‖∑ j : Fin n, if i ≤ j then gradient (f (πSeq s j)) wStar else 0‖ ^ 2 else 0) ≤
        ((n : ℝ) ^ 3 / 3) * G' ^ 2 := by
      have hterm_le (i : Fin n) :
          (if 1 ≤ (i : ℕ) then
            ‖∑ j : Fin n, if i ≤ j then gradient (f (πSeq s j)) wStar else 0‖ ^ 2 else 0) ≤
          (if 1 ≤ (i : ℕ) then ((n : ℝ) - (i : ℝ)) ^ 2 * G' ^ 2 else 0) := by
        by_cases hi : 1 ≤ (i : ℕ)
        · simp only [hi, ↓reduceIte]
          have htri : ‖∑ j : Fin n, if i ≤ j then gradient (f (πSeq s j)) wStar else 0‖ ≤
              ∑ j : Fin n, if i ≤ j then G' else 0 :=
            (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
              split_ifs <;> [exact hgradStar_le _; simp]
          have hcard : (Finset.univ.filter (fun j : Fin n ↦ i ≤ j)).card = n - (i : ℕ) := by
            have hcompl : Finset.univ.filter (fun j : Fin n ↦ i ≤ j) =
                (Finset.univ.map (Fin.castLEEmb i.isLt.le))ᶜ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
                Finset.mem_map, Fin.castLEEmb_apply, Fin.le_def, not_exists, Fin.ext_iff]
              exact ⟨fun hij k hk ↦ by have := k.isLt; simp only [Fin.val_castLE] at hk; omega,
                fun h ↦ by by_contra hlt; push Not at hlt; exact h ⟨j, hlt⟩ rfl⟩
            rw [hcompl, Finset.card_compl, Fintype.card_fin, Finset.card_map,
              Finset.card_univ, Fintype.card_fin]
          have hcnt : (∑ j : Fin n, if i ≤ j then G' else 0) = ((n : ℝ) - (i : ℝ)) * G' := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub i.isLt.le]
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (htri.trans_eq hcnt) 2
        · simp [hi]
      calc _ ≤ ∑ i : Fin n, if 1 ≤ (i : ℕ) then ((n : ℝ) - (i : ℝ)) ^ 2 * G' ^ 2 else 0 :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (∑ i : Fin n, if 1 ≤ (i : ℕ) then ((n : ℝ) - (i : ℝ)) ^ 2 else 0) * G' ^ 2 := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ ≤ ((n : ℝ) ^ 3 / 3) * G' ^ 2 :=
              mul_le_mul_of_nonneg_right (sum_fin_sub_cast_sq_le_cube_div_three n) (sq_nonneg G')
    have hmul := (mul_le_mul_of_nonneg_left htail_le
      (by positivity : 0 ≤ 2 * L * η ^ 3 / (n : ℝ) ^ 3)).trans_eq
      (by field_simp [hn0] : _ = (2 / 3 : ℝ) * L * η ^ 3 * G' ^ 2)
    linarith [hed, hmul, hη_eps_sq]
  have hball_of_gt (m : ℕ) (hgt : ∀ s < m, ε < finiteSumObj f (w s) - objInf (finiteSumObj f)) :
      ∀ s ≤ m, ‖w s - wStar‖ ≤ ‖w₀ - wStar‖ := fun s hs ↦ by
    induction s with
    | zero => simp [w]
    | succ s ih =>
        have hst := hstep s (ih (Nat.lt_of_succ_le hs).le)
        have hs_sq := pow_le_pow_left₀ (norm_nonneg _) (ih (Nat.lt_of_succ_le hs).le) 2
        have hsq : ‖w (s + 1) - wStar‖ ^ 2 ≤ ‖w₀ - wStar‖ ^ 2 := by
          nlinarith [hgt s (Nat.lt_of_succ_le hs)]
        simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.1 hsq
  by_cases hex : ∃ t < T, finiteSumObj f (w t) - objInf (finiteSumObj f) ≤ ε
  · let t₀ : ℕ := Nat.find hex
    have ht₀_spec := Nat.find_spec hex
    have hball := hball_of_gt t₀ fun s hs ↦ by
      have hmin_s := Nat.find_min hex hs; push Not at hmin_s; exact hmin_s (hs.trans ht₀_spec.1)
    refine ⟨⟨t₀, ht₀_spec.1⟩, fun s hs ↦ ?_, ht₀_spec.2⟩
    rw [gradient_finiteSumObj f (w s) fun i ↦ hdiff i (w s), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradient (f i) (w s)‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (w s)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, G' :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            le_ballMaxGradNorm hcont (hball s hs) i) (inv_nonneg.2 hn_pos.le)
      _ = G' := by simp [hn0]
  · exfalso; push Not at hex
    have hball := hball_of_gt T hex
    have hsum_step :
        ∑ s ∈ Finset.range T, (2 * η * (finiteSumObj f (w s) - objInf (finiteSumObj f))) ≤
          ‖w₀ - wStar‖ ^ 2 - ‖w T - wStar‖ ^ 2 + (T : ℝ) * (η * ε) := by
      have h1 : ∑ s ∈ Finset.range T, (2 * η * (finiteSumObj f (w s) - objInf (finiteSumObj f))) ≤
          ∑ s ∈ Finset.range T, ((‖w s - wStar‖ ^ 2 - ‖w (s + 1) - wStar‖ ^ 2) + η * ε) :=
        Finset.sum_le_sum fun s hs ↦ by linarith [hstep s (hball s (Finset.mem_range.1 hs).le)]
      have hsub : ∑ s ∈ Finset.range T, (‖w s - wStar‖ ^ 2 - ‖w (s + 1) - wStar‖ ^ 2) =
          ‖w₀ - wStar‖ ^ 2 - ‖w T - wStar‖ ^ 2 := by
        rw [show ∑ s ∈ Finset.range T, (‖w s - wStar‖ ^ 2 - ‖w (s + 1) - wStar‖ ^ 2) =
          -∑ s ∈ Finset.range T, (‖w (s + 1) - wStar‖ ^ 2 - ‖w s - wStar‖ ^ 2) by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
          Finset.sum_range_sub (fun s ↦ ‖w s - wStar‖ ^ 2) T]; simp [w]
      exact h1.trans_eq <| by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsub]
    have hlow_sum :
        (T : ℝ) * (2 * η * ε) <
          ∑ s ∈ Finset.range T, (2 * η * (finiteSumObj f (w s) - objInf (finiteSumObj f))) := by
      rw [show (T : ℝ) * (2 * η * ε) = ∑ _ ∈ Finset.range T, (2 * η * ε) by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      exact Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.2 hT_pos.ne') fun s hs ↦
        mul_lt_mul_of_pos_left (hex s (Finset.mem_range.1 hs)) (by positivity)
    have hT_mul : ‖w₀ - wStar‖ ^ 2 ≤ (T : ℝ) * (η * ε) := (div_le_iff₀ (mul_pos hη_pos hε)).1 hT_lb
    linarith [hlow_sum, hsum_step, hT_mul, sq_nonneg ‖w T - wStar‖]

end ConvexArbitraryShuffling

/-! ### Counterexample to literal arbitrary-shuffling statement -/

section Counterexample

private def euclid1Equiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 ![r]
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [EuclideanSpace.norm_eq]
    simpa [Real.norm_eq_abs, Fin.sum_univ_one] using (Real.sqrt_sq_eq_abs (x 0)).symm

private lemma euclid1Equiv_apply (x : EuclideanSpace ℝ (Fin 1)) : euclid1Equiv x = x 0 := rfl

private lemma euclid1Equiv_symm_zero (r : ℝ) : euclid1Equiv.symm r 0 = r := rfl

private lemma hasGradientAt_comp_euclid1 {g g' : ℝ → ℝ}
    (hg' : ∀ x : ℝ, HasDerivAt g (g' x) x) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (g ∘ euclid1Equiv) (euclid1Equiv.symm (g' (x 0))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hg' (x 0)).hasFDerivAt.comp x
    euclid1Equiv.toContinuousLinearEquiv.hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_one, Fin.isValue]
  change euclid1Equiv v * g' (x 0) = ⟪euclid1Equiv.symm (g' (x 0)) 0, v 0⟫
  rw [euclid1Equiv_apply, euclid1Equiv_symm_zero, RCLike.inner_apply, conj_trivial]

private lemma hasDerivAt_exp_affine (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (a * (y + b))) (a * Real.exp (a * (x + b))) x := by
  have hi : HasDerivAt (fun y : ℝ ↦ a * (y + b)) a x :=
    (((hasDerivAt_id' x).add_const b).const_mul a).congr_deriv (mul_one a)
  simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (a * (x + b))).comp x hi

private lemma isBallLSmooth_of_hasDerivAt {ℓ g g' g'' : ℝ → ℝ}
    (hcont : ContinuousOn ℓ (Set.Ici 0)) (hmono : MonotoneOn ℓ (Set.Ici 0))
    (hpos : ∀ u, 0 ≤ u → 0 < ℓ u)
    (hg' : ∀ x, HasDerivAt g (g' x) x) (hg'' : ∀ x, HasDerivAt g' (g'' x) x)
    (hbound : ∀ w C : ℝ, 0 < C → ∀ x ∈ Metric.closedBall w (C / ℓ (|g' w| + C)),
      |g'' x| ≤ ℓ (|g' w| + C)) :
    Optimization.IsBallLSmooth ℓ g := by
  have hgrad (x : ℝ) : gradient g x = g' x := by simp [gradient_eq_deriv, (hg' x).deriv]
  rw [Optimization.isBallLSmooth_iff]
  refine ⟨hcont, hmono, hpos, fun x ↦ (hg' x).differentiableAt, fun w C hC w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  simp only [hgrad, Real.norm_eq_abs] at hw₁ hw₂ ⊢
  exact (convex_closedBall w (C / ℓ (|g' w| + C))).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ (hg'' x).differentiableAt)
    (fun x hx ↦ by rw [(hg'' x).deriv, Real.norm_eq_abs]; exact hbound w C hC x hx) hw₂ hw₁

private lemma convexOn_exp_quad_linear (a b c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (a * x + b) + x ^ 2 / 2 + c * x) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hexp := convexOn_exp.2 (Set.mem_univ (a * x + b)) (Set.mem_univ (a * y + b)) hu hv huv
  rw [show u • (a * x + b) + v • (a * y + b) = a * (u • x + v • y) + b by
    simp only [smul_eq_mul]
    rw [show a * (u * x + v * y) + b = a * (u * x + v * y) + (u + v) * b by rw [huv, one_mul]]
    ring] at hexp
  have hsq : (u * x + v * y) ^ 2 / 2 ≤ u * (x ^ 2 / 2) + v * (y ^ 2 / 2) := by
    have hdiff : u * (x ^ 2 / 2) + v * (y ^ 2 / 2) - (u * x + v * y) ^ 2 / 2 =
        u * v * (x - y) ^ 2 / 2 := by
      rw [show u * (x ^ 2 / 2) + v * (y ^ 2 / 2) =
        (u + v) * (u * (x ^ 2 / 2) + v * (y ^ 2 / 2)) by rw [huv, one_mul]]; ring
    linarith [show 0 ≤ u * v * (x - y) ^ 2 / 2 by positivity]
  simp only [smul_eq_mul] at hexp ⊢
  linarith [show c * (u * x + v * y) = u * (c * x) + v * (c * y) by ring]

private lemma convexOn_comp_euclid1 {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (g ∘ euclid1Equiv) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simpa only [Function.comp_def, map_add, map_smul, smul_eq_mul] using
      hg.2 (Set.mem_univ (euclid1Equiv x)) (Set.mem_univ (euclid1Equiv y)) ha hb hab⟩

private lemma cex_exp_neg_le {y : ℝ} (hy : 199 ≤ y) : Real.exp (-y) ≤ (10 ^ 50 : ℝ)⁻¹ := by
  have hexp199 : (10 : ℝ) ^ 50 ≤ Real.exp 199 := by
    have hpow := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 199
    rw [← Real.exp_nat_mul] at hpow
    exact (by norm_num : (10 : ℝ) ^ 50 ≤ 2 ^ 199).trans (by simpa using hpow)
  exact ((Real.exp_le_exp.2 (by linarith : -y ≤ -199)).trans_eq (Real.exp_neg 199)).trans
    (inv_anti₀ (by positivity) hexp199)

private lemma cex_exp_shift_le {K a s w x : ℝ} (hK : 0 < K) (ha : |a| = K)
    (hx : |x - w| ≤ 1 / (4 * K)) :
    Real.exp (a * (x + s)) ≤ 2 * Real.exp (a * (w + s)) := by
  have hq : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    simpa [Real.exp_log zero_lt_two] using
      Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9] : (1 / 4 : ℝ) ≤ Real.log 2)
  have hdiff : a * (x + s) ≤ a * (w + s) + 1 / 4 := by
    have h1 : a * (x - w) ≤ K * |x - w| := by simpa [abs_mul, ha] using le_abs_self (a * (x - w))
    have h2 : K * |x - w| ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left hx hK.le).trans_eq (by field_simp [hK.ne'])
    linarith [show a * (x + s) - a * (w + s) = a * (x - w) by ring]
  calc Real.exp (a * (x + s)) ≤ Real.exp (a * (w + s) + 1 / 4) := Real.exp_le_exp.2 hdiff
    _ = Real.exp (a * (w + s)) * Real.exp (1 / 4) := Real.exp_add _ _
    _ ≤ Real.exp (a * (w + s)) * 2 := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
    _ = 2 * Real.exp (a * (w + s)) := mul_comm _ _

/-- Genuine one-dimensional `n = 2` counterexample refuting the literal arbitrary-shuffling
statement when the smoothness stepsize bound `η ≤ 1 / (2 * L)` is omitted and `G'` is taken over
the sublevel set `S = {w | F(w) ≤ F(w₀)}`: all literal hypotheses hold, yet
`ε < F(w_t) - F^*` for every `t ≤ T` and `G' < ‖∇ F(w_1)‖`. -/
theorem theorem_nonstronglyany_counterexample :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ : ℝ → ℝ) (w₀ wStar : EuclideanSpace ℝ (Fin 1))
      (ε η : ℝ) (πSeq : ℕ → Equiv.Perm (Fin 2)) (T : ℕ),
      BddBelow (Set.range (finiteSumObj f)) ∧
      HasSubquadraticComponentSmoothness ℓ f ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      IsMinOn (finiteSumObj f) Set.univ wStar ∧
      let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | finiteSumObj f w ≤ finiteSumObj f w₀}
      let gradSet : Set ℝ := {r : ℝ | ∃ w ∈ S, ∃ i : Fin 2, r = ‖gradient (f i) w‖}
      let G' : ℝ := sSup gradSet
      let L : ℝ := ℓ (2 * G')
      BddAbove gradSet ∧ 0 < G' ∧
      0 < ε ∧ 0 < T ∧ 0 < η ∧
      η ≤ (1 / G') * Real.sqrt (3 * ε / (2 * L)) ∧
      ‖w₀ - wStar‖ ^ 2 / (η * ε) ≤ (T : ℝ) ∧
      (∀ t ≤ T, ε < finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) -
        objInf (finiteSumObj f)) ∧
      (∃ t : Fin T, G' < ‖gradient (finiteSumObj f)
        (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖) := by
  let K : ℝ := 10 ^ 12
  let shift : ℝ := 1 + 200 / K
  let ℓ : ℝ → ℝ := fun u ↦ 4 + 4 * K * u
  let g₀ : ℝ → ℝ := fun x ↦ Real.exp (-K * (x + shift)) + x ^ 2 / 2 - 10 * x
  let g₁ : ℝ → ℝ := fun x ↦ Real.exp (K * (x - shift)) + x ^ 2 / 2 + 10 * x
  let gAvg : ℝ → ℝ := fun x ↦ (g₀ x + g₁ x) / 2
  let g₀' : ℝ → ℝ := fun x ↦ -K * Real.exp (-K * (x + shift)) + x - 10
  let g₁' : ℝ → ℝ := fun x ↦ K * Real.exp (K * (x - shift)) + x + 10
  let gAvg' : ℝ → ℝ := fun x ↦ (g₀' x + g₁' x) / 2
  let g₀'' : ℝ → ℝ := fun x ↦ K ^ 2 * Real.exp (-K * (x + shift)) + 1
  let g₁'' : ℝ → ℝ := fun x ↦ K ^ 2 * Real.exp (K * (x - shift)) + 1
  let gAvg'' : ℝ → ℝ := fun x ↦ (g₀'' x + g₁'' x) / 2
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := ![g₀ ∘ euclid1Equiv, g₁ ∘ euclid1Equiv]
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let wStar : EuclideanSpace ℝ (Fin 1) := 0
  let ε : ℝ := 1 / 10
  let η : ℝ := 1 / 10 ^ 9
  let πSeq : ℕ → Equiv.Perm (Fin 2) := fun _ ↦ 1
  let T : ℕ := 10 ^ 10 + 1
  have hK_pos : 0 < K := by norm_num [K]
  have hK_mul {t : ℝ} (ht : 1 / 4 ≤ t) : 199 ≤ K * t :=
    (by norm_num [K] : (199 : ℝ) ≤ K * (1 / 4)).trans (mul_le_mul_of_nonneg_left ht hK_pos.le)
  have hgAvg_eq (x : ℝ) :
      gAvg x = (Real.exp (-K * (x + shift)) + Real.exp (K * (x - shift))) / 2 + x ^ 2 / 2 := by
    dsimp only [gAvg, g₀, g₁]; ring
  have hobj_eq : finiteSumObj f = gAvg ∘ euclid1Equiv := by
    ext x
    simp only [finiteSumObj_apply, f, gAvg, Function.comp_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  have hsq_d (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  have h10_d (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 10 * y) 10 x :=
    ((hasDerivAt_id' x).const_mul 10).congr_deriv (mul_one 10)
  have hexp1_d (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Real.exp (K * (y - shift)))
      (K * Real.exp (K * (x - shift))) x := by
    simpa only [sub_eq_add_neg] using hasDerivAt_exp_affine K (-shift) x
  have hg₀'_deriv (x : ℝ) : HasDerivAt g₀ (g₀' x) x :=
    ((hasDerivAt_exp_affine (-K) shift x).fun_add (hsq_d x)).fun_sub (h10_d x)
  have hg₀''_deriv (x : ℝ) : HasDerivAt g₀' (g₀'' x) x :=
    ((((hasDerivAt_exp_affine (-K) shift x).const_mul (-K)).congr_deriv (by ring)).fun_add
      (hasDerivAt_id' x)).sub_const 10
  have hg₁'_deriv (x : ℝ) : HasDerivAt g₁ (g₁' x) x :=
    ((hexp1_d x).fun_add (hsq_d x)).fun_add (h10_d x)
  have hg₁''_deriv (x : ℝ) : HasDerivAt g₁' (g₁'' x) x :=
    ((((hexp1_d x).const_mul K).congr_deriv (by ring)).fun_add (hasDerivAt_id' x)).add_const 10
  have hgAvg'_deriv (x : ℝ) : HasDerivAt gAvg (gAvg' x) x :=
    ((hg₀'_deriv x).fun_add (hg₁'_deriv x)).div_const 2
  have hgAvg''_deriv (x : ℝ) : HasDerivAt gAvg' (gAvg'' x) x :=
    ((hg₀''_deriv x).fun_add (hg₁''_deriv x)).div_const 2
  have hf0_grad (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (f 0) x = euclid1Equiv.symm (g₀' (x 0)) :=
    (hasGradientAt_comp_euclid1 hg₀'_deriv x).gradient
  have hf1_grad (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (f 1) x = euclid1Equiv.symm (g₁' (x 0)) :=
    (hasGradientAt_comp_euclid1 hg₁'_deriv x).gradient
  have hobj_grad (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (finiteSumObj f) x = euclid1Equiv.symm (gAvg' (x 0)) := by
    rw [hobj_eq]; exact (hasGradientAt_comp_euclid1 hgAvg'_deriv x).gradient
  have hsubq : Optimization.IsSubquadraticModulus ℓ :=
    Optimization.isSubquadraticModulus_affine (by norm_num) (by positivity)
  have hK2_exp (y : ℝ) (hy : 199 ≤ y) : K ^ 2 * Real.exp (-y) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (cex_exp_neg_le hy) (sq_nonneg K)).trans (by norm_num [K])
  have hK_exp (y : ℝ) (hy : 199 ≤ y) : K * Real.exp (-y) ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_left (cex_exp_neg_le hy) hK_pos.le).trans (by norm_num [K])
  have hrad_sub {u C w x : ℝ} (hu : 0 ≤ u) (hC : 0 < C)
      (hx : x ∈ Metric.closedBall w (C / ℓ (u + C))) : |x - w| ≤ 1 / (4 * K) := by
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have hℓ_lb : 4 * K * C ≤ ℓ (u + C) := by
      have : 0 ≤ 4 * K * u := by positivity
      dsimp only [ℓ]; linarith
    exact hx.trans <| (div_le_div_of_nonneg_left hC.le (by positivity) hℓ_lb).trans_eq
      (by field_simp [hC.ne', hK_pos.ne'])
  have h14K : 1 / (4 * K) ≤ 1 / 4 := by norm_num [K]
  have hg₀_smooth : Optimization.IsBallLSmooth ℓ g₀ := by
    refine isBallLSmooth_of_hasDerivAt hsubq.continuousOn hsubq.monotoneOn
      (fun _ hu ↦ hsubq.pos hu) hg₀'_deriv hg₀''_deriv fun w C hC x hx ↦ ?_
    have hxw := hrad_sub (abs_nonneg _) hC hx
    rw [abs_of_nonneg (by dsimp only [g₀'']; positivity)]
    have hKC : 0 ≤ 4 * K * C := by positivity
    have hℓ_eq : ℓ (|g₀' w| + C) = 4 + 4 * K * |g₀' w| + 4 * K * C := by dsimp only [ℓ]; ring
    by_cases hw : w ≤ 0
    · have hexp_dbl := cex_exp_shift_le (s := shift) hK_pos
        (by rw [abs_neg, abs_of_pos hK_pos]) hxw
      have hderiv_lb : K * Real.exp (-K * (w + shift)) ≤ |g₀' w| :=
        (le_neg.2 (by dsimp only [g₀']; linarith)).trans (neg_le_abs _)
      have hterm : K ^ 2 * Real.exp (-K * (x + shift)) ≤ 2 * K * |g₀' w| :=
        calc K ^ 2 * Real.exp (-K * (x + shift))
            ≤ K ^ 2 * (2 * Real.exp (-K * (w + shift))) :=
              mul_le_mul_of_nonneg_left hexp_dbl (sq_nonneg K)
          _ = 2 * K * (K * Real.exp (-K * (w + shift))) := by ring
          _ ≤ 2 * K * |g₀' w| := mul_le_mul_of_nonneg_left hderiv_lb (by positivity)
      have hKw : 0 ≤ 2 * K * |g₀' w| := by positivity
      dsimp only [g₀'']; linarith only [hterm, hKw, hKC, hℓ_eq]
    · have hx_lb : 1 / 4 ≤ x + shift := by
        have h1 : -(1 / (4 * K)) ≤ x - w := (abs_le.1 hxw).1
        have h0 : 0 < w := not_le.1 hw
        dsimp only [shift]; linarith [show (0 : ℝ) < 200 / K by positivity]
      have hexp1 : K ^ 2 * Real.exp (-K * (x + shift)) ≤ 1 := by
        simpa [neg_mul] using hK2_exp (K * (x + shift)) (hK_mul hx_lb)
      have hKw : 0 ≤ 4 * K * |g₀' w| := by positivity
      dsimp only [g₀'']; linarith only [hexp1, hKw, hKC, hℓ_eq]
  have hg₁_eq : g₁ = g₀ ∘ (LinearIsometryEquiv.neg ℝ) := by
    ext x; change g₁ x = g₀ (-x); dsimp only [g₁, g₀]
    rw [show -K * (-x + shift) = K * (x - shift) by ring]; ring
  have hg₁_smooth : Optimization.IsBallLSmooth ℓ g₁ := by
    rw [hg₁_eq]; exact hg₀_smooth.comp_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ)
  have hgAvg_smooth : Optimization.IsBallLSmooth ℓ gAvg := by
    have hnonneg_case (w C x : ℝ) (hw : 0 ≤ w) (hC : 0 < C) (hxw : |x - w| ≤ 1 / (4 * K)) :
        gAvg'' x ≤ ℓ (|gAvg' w| + C) := by
      have hKC : 0 ≤ 4 * K * C := by positivity
      have hKw : 0 ≤ 4 * K * |gAvg' w| := by positivity
      have h200 : (0 : ℝ) < 200 / K := by positivity
      have hℓ_eq : ℓ (|gAvg' w| + C) = 4 + 4 * K * |gAvg' w| + 4 * K * C := by dsimp only [ℓ]; ring
      have h0_x : K ^ 2 * Real.exp (-K * (x + shift)) ≤ 1 := by
        have := (abs_le.1 hxw).1
        simpa [neg_mul] using hK2_exp (K * (x + shift)) (hK_mul (by dsimp only [shift]; linarith))
      by_cases hw_hi : 1 / 2 ≤ w
      · have hw_neg : K / 2 * Real.exp (-K * (w + shift)) ≤ 1 / 2 := by
          have hk := hK_exp (K * (w + shift)) (hK_mul (by dsimp only [shift]; linarith))
          rw [neg_mul]; linarith only [hk]
        have hderiv_lb : K / 2 * Real.exp (K * (w - shift)) ≤ |gAvg' w| :=
          (by dsimp only [gAvg', g₀', g₁']; linarith only [hw_hi, hw_neg] :
            K / 2 * Real.exp (K * (w - shift)) ≤ gAvg' w).trans (le_abs_self _)
        have hexp_dbl : Real.exp (K * (x - shift)) ≤ 2 * Real.exp (K * (w - shift)) := by
          simpa [sub_eq_add_neg] using cex_exp_shift_le (s := -shift) hK_pos (abs_of_pos hK_pos) hxw
        have hterm1 : K ^ 2 * Real.exp (K * (x - shift)) ≤ 4 * K * |gAvg' w| :=
          calc K ^ 2 * Real.exp (K * (x - shift))
              ≤ K ^ 2 * (2 * Real.exp (K * (w - shift))) :=
                mul_le_mul_of_nonneg_left hexp_dbl (sq_nonneg K)
            _ = 4 * K * (K / 2 * Real.exp (K * (w - shift))) := by ring
            _ ≤ 4 * K * |gAvg' w| := mul_le_mul_of_nonneg_left hderiv_lb (by positivity)
        dsimp only [gAvg'', g₀'', g₁'']; rw [div_le_iff₀ zero_lt_two]
        linarith only [h0_x, hterm1, hKw, hKC, hℓ_eq]
      · have hw_lt : w < 1 / 2 := not_le.1 hw_hi
        have hb1 : K ^ 2 * Real.exp (K * (x - shift)) ≤ 1 := by
          have := (abs_le.1 hxw).2
          simpa [show K * (x - shift) = -(K * (shift - x)) by ring] using
            hK2_exp (K * (shift - x)) (hK_mul (by dsimp only [shift]; linarith))
        dsimp only [gAvg'', g₀'', g₁'']; rw [div_le_iff₀ zero_lt_two]
        linarith only [h0_x, hb1, hKw, hKC, hℓ_eq]
    refine isBallLSmooth_of_hasDerivAt hsubq.continuousOn hsubq.monotoneOn
      (fun _ hu ↦ hsubq.pos hu) hgAvg'_deriv hgAvg''_deriv fun w C hC x hx ↦ ?_
    have hxw := hrad_sub (abs_nonneg _) hC hx
    rw [abs_of_nonneg (by dsimp only [gAvg'', g₀'', g₁'']; positivity)]
    by_cases hw : 0 ≤ w
    · exact hnonneg_case w C x hw hC hxw
    · have h'' : gAvg'' (-x) = gAvg'' x := by
        dsimp only [gAvg'', g₀'', g₁'']
        rw [show -K * (-x + shift) = K * (x - shift) by ring,
          show K * (-x - shift) = -K * (x + shift) by ring]; ring
      have h' : gAvg' (-w) = -gAvg' w := by
        dsimp only [gAvg', g₀', g₁']
        rw [show -K * (-w + shift) = K * (w - shift) by ring,
          show K * (-w - shift) = -K * (w + shift) by ring]; ring
      have hxw' : |-x - -w| ≤ 1 / (4 * K) := by
        rw [show -x - -w = -(x - w) by ring, abs_neg]; exact hxw
      simpa only [h'', h', abs_neg] using hnonneg_case (-w) C (-x) (by linarith) hC hxw'
  have hsmooth : HasSubquadraticComponentSmoothness ℓ f := by
    rw [hasSubquadraticComponentSmoothness_iff]
    refine ⟨hsubq, hobj_eq ▸ hgAvg_smooth.comp_linearIsometryEquiv euclid1Equiv, fun i ↦ ?_⟩
    fin_cases i
    · exact hg₀_smooth.comp_linearIsometryEquiv euclid1Equiv
    · exact hg₁_smooth.comp_linearIsometryEquiv euclid1Equiv
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    fin_cases i
    · change ConvexOn ℝ Set.univ (g₀ ∘ euclid1Equiv)
      refine convexOn_comp_euclid1 ?_
      convert convexOn_exp_quad_linear (-K) (-K * shift) (-10) using 1
      ext x; dsimp only [g₀]; rw [show -K * (x + shift) = -K * x + -K * shift by ring]; ring
    · change ConvexOn ℝ Set.univ (g₁ ∘ euclid1Equiv)
      refine convexOn_comp_euclid1 ?_
      convert convexOn_exp_quad_linear K (-(K * shift)) 10 using 1
      ext x; dsimp only [g₁]; rw [show K * (x - shift) = K * x + -(K * shift) by ring]
  have hgAvg_min (x : ℝ) : gAvg 0 ≤ gAvg x := by
    have h2 : 2 ≤ Real.exp (-K * x) + Real.exp (K * x) := by
      set e := Real.exp (K * x)
      have he : 0 < e := Real.exp_pos _
      have hdiv := div_le_div_of_nonneg_right
        (by linarith only [sq_nonneg (e - 1)] : 2 * e ≤ e ^ 2 + 1) he.le
      rw [show (2 * e) / e = 2 by field_simp [he.ne'],
        show (e ^ 2 + 1) / e = e + e⁻¹ by field_simp [he.ne']] at hdiv
      rw [neg_mul, Real.exp_neg]; exact hdiv.trans_eq (add_comm _ _)
    have hmul : Real.exp (-K * shift) ≤
        (Real.exp (-K * shift) * (Real.exp (-K * x) + Real.exp (K * x))) / 2 :=
      (le_div_iff₀ zero_lt_two).2 (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    have hsplit : gAvg x =
        (Real.exp (-K * shift) * (Real.exp (-K * x) + Real.exp (K * x))) / 2 + x ^ 2 / 2 := by
      rw [hgAvg_eq, show -K * (x + shift) = (-K * shift) + (-K * x) by ring,
        show K * (x - shift) = (-K * shift) + (K * x) by ring, Real.exp_add, Real.exp_add]; ring
    have h0 : gAvg 0 = Real.exp (-K * shift) := by rw [hgAvg_eq]; simp [neg_mul]
    calc gAvg 0 = Real.exp (-K * shift) := h0
      _ ≤ _ := hmul
      _ ≤ _ + x ^ 2 / 2 := le_add_of_nonneg_right (by positivity)
      _ = gAvg x := hsplit.symm
  have hmin : IsMinOn (finiteSumObj f) Set.univ wStar := fun w _ ↦ by
    change finiteSumObj f wStar ≤ finiteSumObj f w; rw [hobj_eq]
    simpa only [Function.comp_apply, euclid1Equiv_apply, show wStar 0 = 0 from rfl] using
      hgAvg_min (w 0)
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨finiteSumObj f wStar, by rintro _ ⟨w, rfl⟩; exact hmin (Set.mem_univ w)⟩
  have hinf_eq : objInf (finiteSumObj f) = Real.exp (-K * shift) := by
    rw [← finiteSumObj_eq_objInf_of_isMinOn hmin, hobj_eq]
    simp only [Function.comp_apply, euclid1Equiv_apply, show wStar 0 = 0 from rfl, hgAvg_eq]
    simp [neg_mul]
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {w | finiteSumObj f w ≤ finiteSumObj f w₀}
  let gradSet : Set ℝ := {r : ℝ | ∃ w ∈ S, ∃ i : Fin 2, r = ‖gradient (f i) w‖}
  have hw₀_0 : w₀ 0 = 1 := rfl
  have hF0_ub : finiteSumObj f w₀ ≤ 1 / 2 + (10 ^ 50 : ℝ)⁻¹ := by
    rw [hobj_eq]; simp only [Function.comp_apply, euclid1Equiv_apply, hw₀_0, hgAvg_eq]
    have h1 : Real.exp (-K * (1 + shift)) ≤ (10 ^ 50 : ℝ)⁻¹ := by
      simpa [neg_mul] using cex_exp_neg_le (by dsimp only [shift]; norm_num [K] :
        199 ≤ K * (1 + shift))
    have h2 : Real.exp (K * (1 - shift)) ≤ (10 ^ 50 : ℝ)⁻¹ := by
      simpa [show K * (1 - shift) = -(K * (shift - 1)) by ring] using
        cex_exp_neg_le (by dsimp only [shift]; norm_num [K] : 199 ≤ K * (shift - 1))
    linarith only [h1, h2]
  have hup_grad : ∀ r ∈ gradSet, r ≤ 12 := by
    rintro r ⟨w, hw, i, rfl⟩
    have hz_sq : (w 0) ^ 2 / 2 ≤ 1 / 2 + (10 ^ 50 : ℝ)⁻¹ := by
      have hexp : 0 ≤ (Real.exp (-K * (w 0 + shift)) + Real.exp (K * (w 0 - shift))) / 2 := by
        positivity
      have hle := le_trans hw hF0_ub
      rw [hobj_eq] at hle; simp only [Function.comp_apply, euclid1Equiv_apply, hgAvg_eq] at hle
      linarith only [hle, hexp]
    have hz_abs : |w 0| ≤ 1 + 1 / K := by
      have hsq : (w 0) ^ 2 ≤ (1 + 1 / K) ^ 2 := by
        linarith only [hz_sq, show 1 + 2 * (10 ^ 50 : ℝ)⁻¹ ≤ (1 + 1 / K) ^ 2 by norm_num [K]]
      simpa only [abs_of_nonneg (by positivity : 0 ≤ 1 + 1 / K)] using sq_le_sq.1 hsq
    have hK_lo : 199 ≤ K * (w 0 + shift) := by
      have h2 : 199 / K ≤ w 0 + shift := by dsimp only [shift]; linarith only [(abs_le.1 hz_abs).1]
      exact (by field_simp [hK_pos.ne'] : (199 : ℝ) = K * (199 / K)).trans_le
        (mul_le_mul_of_nonneg_left h2 hK_pos.le)
    have hK_hi : 199 ≤ K * (shift - w 0) := by
      have h2 : 199 / K ≤ shift - w 0 := by dsimp only [shift]; linarith only [(abs_le.1 hz_abs).2]
      exact (by field_simp [hK_pos.ne'] : (199 : ℝ) = K * (199 / K)).trans_le
        (mul_le_mul_of_nonneg_left h2 hK_pos.le)
    have hinvK : 1 / K ≤ (1 / 10 : ℝ) := by norm_num [K]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hf0_grad, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      have h1 : K * Real.exp (-K * (w 0 + shift)) ≤ 1 / 100 := by
        simpa [neg_mul] using hK_exp (K * (w 0 + shift)) hK_lo
      have h2 : |g₀' (w 0)| ≤ K * Real.exp (-K * (w 0 + shift)) + |w 0| + 10 := by
        dsimp only [g₀']
        have ha := abs_add_le (-(K * Real.exp (-K * (w 0 + shift)))) (w 0 - 10)
        rw [abs_neg, abs_of_nonneg (mul_nonneg hK_pos.le (Real.exp_pos _).le)] at ha
        have hb : |w 0 - 10| ≤ |w 0| + 10 := by simpa using abs_sub (w 0) 10
        rw [show -K * Real.exp (-K * (w 0 + shift)) + w 0 - 10 =
          -(K * Real.exp (-K * (w 0 + shift))) + (w 0 - 10) by ring]
        linarith only [ha, hb]
      calc |g₀' (w 0)| ≤ K * Real.exp (-K * (w 0 + shift)) + |w 0| + 10 := h2
        _ ≤ 1 / 100 + (1 + 1 / K) + 10 := by gcongr
        _ ≤ 1 / 100 + (1 + 1 / 10) + 10 := by gcongr
        _ ≤ 12 := by norm_num
    · rw [hf1_grad, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
      have h1 : K * Real.exp (K * (w 0 - shift)) ≤ 1 / 100 := by
        simpa [show K * (w 0 - shift) = -(K * (shift - w 0)) by ring] using
          hK_exp (K * (shift - w 0)) hK_hi
      have h2 : |g₁' (w 0)| ≤ K * Real.exp (K * (w 0 - shift)) + |w 0| + 10 := by
        dsimp only [g₁']
        have ha := abs_add_le (K * Real.exp (K * (w 0 - shift)) + w 0) 10
        have hb := abs_add_le (K * Real.exp (K * (w 0 - shift))) (w 0)
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)] at ha
        rw [abs_of_nonneg (mul_nonneg hK_pos.le (Real.exp_pos _).le)] at hb
        linarith only [ha, hb]
      calc |g₁' (w 0)| ≤ K * Real.exp (K * (w 0 - shift)) + |w 0| + 10 := h2
        _ ≤ 1 / 100 + (1 + 1 / K) + 10 := by gcongr
        _ ≤ 1 / 100 + (1 + 1 / 10) + 10 := by gcongr
        _ ≤ 12 := by norm_num
  have hbdd : BddAbove gradSet := ⟨12, hup_grad⟩
  have hw₀_mem : ‖gradient (f 1) w₀‖ ∈ gradSet :=
    ⟨w₀, (le_rfl : finiteSumObj f w₀ ≤ finiteSumObj f w₀), 1, rfl⟩
  have hG'_lb : 11 ≤ sSup gradSet := by
    have hr₀ : 11 ≤ ‖gradient (f 1) w₀‖ := by
      rw [hf1_grad, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, hw₀_0]
      exact (by dsimp only [g₁']; linarith [mul_pos hK_pos (Real.exp_pos (K * (1 - shift)))]:
        11 ≤ g₁' 1).trans (le_abs_self _)
    exact hr₀.trans (le_csSup hbdd hw₀_mem)
  have hG'_ub : sSup gradSet ≤ 12 := csSup_le ⟨‖gradient (f 1) w₀‖, hw₀_mem⟩ hup_grad
  let w : ℕ → EuclideanSpace ℝ (Fin 1) := shufflingIterate f (fun _ ↦ η) πSeq w₀
  let z : ℕ → ℝ := fun t ↦ (w t) 0
  have hz_step (t : ℕ) :
      z (t + 1) = (z t - (η / 2) * g₀' (z t)) - (η / 2) * g₁' (z t - (η / 2) * g₀' (z t)) := by
    have h1 : shufflingEpoch f η 1 (w t) 1 = w t - (η / 2) • gradient (f 0) (w t) := by
      rw [shufflingEpoch_succ_of_lt _ _ _ _ (by decide : 0 < 2), shufflingEpoch_zero]
      simp [Equiv.Perm.one_apply]
    have h2 : shufflingEpoch f η 1 (w t) 2 =
        shufflingEpoch f η 1 (w t) 1 - (η / 2) • gradient (f 1) (shufflingEpoch f η 1 (w t) 1) := by
      rw [shufflingEpoch_succ_of_lt _ _ _ _ (by decide : 1 < 2)]; simp [Equiv.Perm.one_apply]
    rw [show z (t + 1) = (shufflingEpoch f η 1 (w t) 2) 0 by simp [z, w, πSeq],
      h2, h1, hf0_grad, hf1_grad]
    simp [z, euclid1Equiv_symm_zero]
  have hz1 : z 1 ≤ -10 := by
    have hstep0 := hz_step 0
    rw [show z 0 = 1 by simp [z, w, hw₀_0]] at hstep0
    set zmid := 1 - (η / 2) * g₀' 1
    have hK_1 : K * Real.exp (-K * (1 + shift)) ≤ 1 / 100 := by
      simpa [neg_mul] using hK_exp (K * (1 + shift)) (by dsimp only [shift]; norm_num [K])
    have hg₀_bd : -10 ≤ g₀' 1 ∧ g₀' 1 ≤ -9 := by
      have hpos : 0 ≤ K * Real.exp (-K * (1 + shift)) := by positivity
      dsimp only [g₀']; rw [neg_mul]
      constructor
      · calc (-10 : ℝ) ≤ -(1 / 100) + 1 - 10 := by norm_num
          _ ≤ -(K * Real.exp (-K * (1 + shift))) + 1 - 10 := by gcongr
      · calc -(K * Real.exp (-K * (1 + shift))) + 1 - 10 ≤ -0 + 1 - 10 := by gcongr
          _ = -9 := by norm_num
    have hzmid_bd : 1 + 9 / 2 * η ≤ zmid ∧ zmid ≤ 2 := by
      dsimp only [zmid, η]; constructor <;> linarith only [hg₀_bd.1, hg₀_bd.2]
    have hexp_mid : 4301 ≤ Real.exp (K * (zmid - shift)) := by
      have h1 := Real.add_one_le_exp (K * (zmid - shift))
      have h2 : 4300 ≤ K * (zmid - shift) := by
        dsimp only [shift, K, η] at hzmid_bd ⊢; linarith only [hzmid_bd.1]
      linarith only [h1, h2]
    have hg₁_lb : 4301 * K + 11 ≤ g₁' zmid := by
      dsimp only [g₁']; nlinarith only [hexp_mid, hK_pos, hzmid_bd.1, show 0 < η by norm_num [η]]
    have hnum : 2 - (η / 2) * (4301 * K + 11) ≤ -10 := by norm_num [η, K]
    change z 1 = zmid - (η / 2) * g₁' zmid at hstep0
    nlinarith only [hstep0, hzmid_bd.2, hg₁_lb, hnum, show 0 < η by norm_num [η]]
  have hz_all (k : ℕ) : z (k + 1) ≤ -10 := by
    induction k with
    | zero => exact hz1
    | succ k ih =>
        have hstep := hz_step (k + 1)
        set u := z (k + 1); set zmid := u - (η / 2) * g₀' u
        have hshift2 : shift ≤ 2 := by dsimp only [shift, K]; norm_num
        have hexp_u : K * (-u - 2) ≤ Real.exp (-K * (u + shift)) := by
          nlinarith only [Real.add_one_le_exp (-K * (u + shift)), hshift2, hK_pos]
        have hzmid_lb : 10 ^ 14 * (-u) ≤ zmid := by
          have h1 : zmid =
              (1 - η / 2) * u + 5 * η + (η / 2 * K) * Real.exp (-K * (u + shift)) := by
            dsimp only [zmid, g₀']; ring
          have h2 := mul_le_mul_of_nonneg_left hexp_u (by positivity : 0 ≤ η / 2 * K)
          norm_num [η, K] at h1 h2 ⊢; linarith only [ih, h1, h2]
        have hzmid_ge : 10 ^ 15 ≤ zmid := by linarith only [ih, hzmid_lb]
        have hexp_mid : 1 + K * (zmid / 2) ≤ Real.exp (K * (zmid - shift)) := by
          have h1 := Real.add_one_le_exp (K * (zmid - shift))
          have h2 : K * (zmid / 2) ≤ K * (zmid - shift) :=
            mul_le_mul_of_nonneg_left (by linarith only [hshift2, hzmid_ge]) hK_pos.le
          rw [add_comm]; exact (add_le_add_left h2 1).trans h1
        have hz2 : z (k + 1 + 1) =
            (1 - η / 2) * zmid - 5 * η - (η / 2 * K) * Real.exp (K * (zmid - shift)) := by
          change z (k + 1 + 1) = zmid - (η / 2) * g₁' zmid at hstep
          rw [hstep]; dsimp only [g₁']; ring
        have h2 := mul_le_mul_of_nonneg_left hexp_mid (by positivity : 0 ≤ η / 2 * K)
        norm_num [η, K] at hz2 h2 ⊢; linarith only [hzmid_ge, hz2, h2]
  refine ⟨f, ℓ, w₀, wStar, ε, η, πSeq, T, hlow, hsmooth, hconv, hmin, ?_⟩
  dsimp only
  refine ⟨hbdd, by linarith only [hG'_lb], by norm_num [ε], by norm_num [T], by norm_num [η],
    ?_, ?_, ?_, ?_⟩
  · set G' := sSup gradSet
    have hG'_pos : 0 < G' := by linarith only [hG'_lb]
    have hL_pos : 0 < ℓ (2 * G') := hsubq.pos (by positivity)
    have hL_ub : ℓ (2 * G') ≤ 10 ^ 14 := by dsimp only [ℓ, K]; linarith only [hG'_ub]
    have hsq : (η * G') ^ 2 ≤ 3 * ε / (2 * ℓ (2 * G')) := by
      have hnum : (η * G') ^ 2 ≤ 144 / 10 ^ 18 :=
        (pow_le_pow_left₀ (mul_nonneg (by norm_num [η]) hG'_pos.le)
          (by dsimp only [η]; linarith only [hG'_ub] : η * G' ≤ 12 / 10 ^ 9) 2).trans_eq
          (by norm_num)
      rw [le_div_iff₀ (by positivity)]; dsimp only [ε]; nlinarith only [hnum, hL_ub, hL_pos]
    exact (by field_simp [hG'_pos.ne'] : η = (1 / G') * (η * G')).trans_le
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq) (by positivity))
  · rw [show ‖w₀ - wStar‖ = 1 by simp [wStar, EuclideanSpace.norm_eq, w₀]]; norm_num [η, ε, T]
  · intro t _
    rw [hinf_eq, hobj_eq]
    have hinf_ub : Real.exp (-K * shift) ≤ 1 / 100 := by
      simpa [neg_mul] using
        (cex_exp_neg_le (by dsimp only [shift]; norm_num [K] : 199 ≤ K * shift)).trans (by norm_num)
    cases t with
    | zero =>
      rw [show (gAvg ∘ euclid1Equiv) (shufflingIterate f (fun _ ↦ η) πSeq w₀ 0) = gAvg 1 by
        rw [shufflingIterate_zero]; rfl, hgAvg_eq]
      have he : 0 ≤ (Real.exp (-K * (1 + shift)) + Real.exp (K * (1 - shift))) / 2 := by positivity
      dsimp only [ε]; linarith only [hinf_ub, he]
    | succ k =>
      have hzsq : 100 ≤ (z (k + 1)) ^ 2 := by nlinarith only [hz_all k]
      have he : 0 ≤ (Real.exp (-K * (z (k + 1) + shift)) +
          Real.exp (K * (z (k + 1) - shift))) / 2 := by positivity
      have hF_lb : 50 ≤ gAvg (z (k + 1)) := by rw [hgAvg_eq]; linarith only [he, hzsq]
      simp only [Function.comp_apply, euclid1Equiv_apply]
      exact lt_of_lt_of_le (by norm_num [ε]) (sub_le_sub hF_lb hinf_ub)
  · refine ⟨⟨1, by norm_num [T]⟩, ?_⟩
    change sSup gradSet < ‖gradient (finiteSumObj f) (w 1)‖
    rw [hobj_grad, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
    have hshift2 : shift ≤ 2 := by dsimp only [shift, K]; norm_num
    have hneg_exp : 8 * K ≤ Real.exp (-K * (z 1 + shift)) := by
      nlinarith only [Real.add_one_le_exp (-K * (z 1 + shift)), hz1, hshift2, hK_pos]
    have hpos_exp : Real.exp (K * (z 1 - shift)) ≤ 1 := Real.exp_le_one_iff.2 (by
      nlinarith only [hz1, hshift2, hK_pos, show 1 ≤ shift by dsimp only [shift, K]; norm_num])
    have hg_neg : gAvg' (z 1) ≤ -100 := by
      have h1 : K / 2 * Real.exp (K * (z 1 - shift)) ≤ K / 2 := by
        simpa using mul_le_mul_of_nonneg_left hpos_exp (by positivity : 0 ≤ K / 2)
      have h2 : 4 * K ^ 2 ≤ K / 2 * Real.exp (-K * (z 1 + shift)) := by
        linarith only [mul_le_mul_of_nonneg_left hneg_exp (by positivity : 0 ≤ K / 2)]
      have hK_big : 4 * K ^ 2 - K / 2 ≥ 100 := by norm_num [K]
      dsimp only [gAvg', g₀', g₁']; linarith only [hz1, h1, h2, hK_big]
    have h100 : 100 ≤ |gAvg' (z 1)| :=
      (by linarith only [hg_neg] : (100 : ℝ) ≤ -gAvg' (z 1)).trans (neg_le_abs _)
    linarith only [h100, hG'_ub]

end Counterexample

/-! ### Joint non-vacuity witness -/

section NonVacuity

/-- Concrete intended-domain (`n = 2`, `d = 1`) witness proving joint satisfiability of all
hypotheses of both `convex_random_reshuffling` and `convex_arbitrary_shuffling`. -/
theorem convex_hypotheses_nonempty :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ : ℝ → ℝ) (A σ δ ε η : ℝ)
      (w₀ wStar : EuclideanSpace ℝ (Fin 1)) (T : ℕ),
      BddBelow (Set.range (finiteSumObj f)) ∧
      HasSubquadraticComponentSmoothness ℓ f ∧
      HasBoundedGradientVariance A σ f ∧
      (∀ i : Fin 2, ConvexOn ℝ Set.univ (f i)) ∧
      IsMinOn (finiteSumObj f) Set.univ wStar ∧
      (∃ (m : MeasurableSpace (Equiv.Perm (Fin 2))),
        @MeasurableSingletonClass (Equiv.Perm (Fin 2)) m) ∧
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧ 0 < T ∧ 0 < η ∧
      (let Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
       let G := Optimization.gradSublevelSup ℓ (4 * Δ₁ / δ)
       let G' := Real.sqrt (2 * (1 + (2 : ℝ) * A)) * G + Real.sqrt (2 * (2 : ℝ)) * σ
       let L := ℓ (2 * G')
       let σStarSq := (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradient (f i) wStar‖ ^ 2
       η ≤ 1 / (2 * L * Real.sqrt (A / (2 : ℝ) + 1)) ∧
       (T : ℝ) * η ^ 3 ≤ (2 : ℝ) * Δ₁ / (L ^ 2 * σ ^ 2) ∧
       2 * L * (T : ℝ) * σStarSq * η ^ 3 ≤ 3 * (2 : ℝ) * ‖w₀ - wStar‖ ^ 2 ∧
       4 * ‖w₀ - wStar‖ ^ 2 / (η * δ * ε) ≤ (T : ℝ)) ∧
      (let G' := ballMaxGradNorm f w₀ wStar
       let L := ℓ (2 * G')
       η ≤ 1 / (2 * L) ∧
       η * G' ≤ Real.sqrt (3 * ε / (2 * L)) ∧
       ‖w₀ - wStar‖ ^ 2 / (η * ε) ≤ (T : ℝ)) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![fun w ↦ ‖w‖ ^ 2 / 2 + w 0, fun w ↦ ‖w‖ ^ 2 / 2 - w 0]
  let ℓ : ℝ → ℝ := fun _ ↦ 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hc_inner (w : EuclideanSpace ℝ (Fin 1)) : ⟪c, w⟫ = w 0 := by simp [c, PiLp.inner_apply]
  have hc_norm : ‖c‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [c]
  have hobj_eq : finiteSumObj f = fun w ↦ ‖w‖ ^ 2 / 2 := by
    ext w; simp [finiteSumObj_apply, f, Fin.sum_univ_two]; ring
  have hgrad_half (w : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ w) w :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt w
  have hlin_fd (w : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (innerSL ℝ c) w :=
    ((innerSL ℝ c).hasFDerivAt (x := w)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by rw [innerSL_apply_apply, hc_inner])
  have hf0_fd (w : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt (f 0) (innerSL ℝ (w + c)) w := by
    change HasFDerivAt (fun x ↦ ‖x‖ ^ 2 / 2 + x 0) _ w
    exact ((hgrad_half w).add (hlin_fd w)).congr_fderiv (by ext v; simp)
  have hf1_fd (w : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt (f 1) (innerSL ℝ (w - c)) w := by
    change HasFDerivAt (fun x ↦ ‖x‖ ^ 2 / 2 - x 0) _ w
    exact ((hgrad_half w).sub (hlin_fd w)).congr_fderiv (by ext v; simp)
  have hf0_grad (w : EuclideanSpace ℝ (Fin 1)) : gradient (f 0) w = w + c :=
    (hasGradientAt_iff_hasFDerivAt.2 (hf0_fd w)).gradient
  have hf1_grad (w : EuclideanSpace ℝ (Fin 1)) : gradient (f 1) w = w - c :=
    (hasGradientAt_iff_hasFDerivAt.2 (hf1_fd w)).gradient
  have hobj_grad (w : EuclideanSpace ℝ (Fin 1)) : gradient (finiteSumObj f) w = w := by
    rw [hobj_eq]; exact (hasGradientAt_iff_hasFDerivAt.2 (hgrad_half w)).gradient
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨0, fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity⟩
  have hinf : objInf (finiteSumObj f) = 0 := by
    rw [objInf_def]
    exact le_antisymm (csInf_le hlow ⟨0, by rw [hobj_eq]; simp⟩)
      (le_csInf (Set.range_nonempty _) fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity)
  have hsmooth : HasSubquadraticComponentSmoothness ℓ f := by
    rw [hasSubquadraticComponentSmoothness_iff]
    refine ⟨Optimization.isSubquadraticModulus_const zero_lt_one,
      hobj_eq ▸ Optimization.isBallLSmooth_half_norm_sq, fun i ↦ ?_⟩
    fin_cases i
    · exact Optimization.isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one
        ⟨zero_le_one, hf0_fd, fun x y ↦ by simp⟩
    · exact Optimization.isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one
        ⟨zero_le_one, hf1_fd, fun x y ↦ by simp⟩
  have hvar : HasBoundedGradientVariance 1 1 f := by
    rw [hasBoundedGradientVariance_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun w ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, hf0_grad, hf1_grad, hobj_grad, add_sub_cancel_left,
      sub_sub_cancel_left, norm_neg, hc_norm, one_pow]; norm_num
  have hconv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun i ↦ by
    have hsq (w : EuclideanSpace ℝ (Fin 1)) : ‖w‖ ^ 2 = (w 0) ^ 2 := by
      have h := congrArg (· ^ 2) (euclid1Equiv.norm_map w)
      rw [euclid1Equiv_apply, Real.norm_eq_abs, sq_abs] at h; exact h.symm
    have hpm (s : ℝ) : ConvexOn ℝ Set.univ (fun w : EuclideanSpace ℝ (Fin 1) ↦
        ‖w‖ ^ 2 / 2 + s * w 0) := by
      have heq : (fun w : EuclideanSpace ℝ (Fin 1) ↦ ‖w‖ ^ 2 / 2 + s * w 0) =
          (fun x : ℝ ↦ (Real.exp (0 * x + 0) + x ^ 2 / 2 + s * x) + (-1)) ∘ euclid1Equiv := by
        ext w; simp [euclid1Equiv_apply, hsq w]; ring
      rw [heq]
      exact convexOn_comp_euclid1
        ((convexOn_exp_quad_linear 0 0 s).add (convexOn_const (-1) convex_univ))
    fin_cases i
    · convert hpm 1 using 1; ext w; simp [f]
    · convert hpm (-1) using 1; ext w; simp [f]; ring
  have hmin : IsMinOn (finiteSumObj f) Set.univ 0 := fun w _ ↦ by
    change finiteSumObj f 0 ≤ finiteSumObj f w; rw [hobj_eq]
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] using
      (by positivity : (0 : ℝ) ≤ ‖w‖ ^ 2 / 2)
  have hw₀_norm : ‖w₀ - (0 : EuclideanSpace ℝ (Fin 1))‖ = 2 := by
    rw [sub_zero, EuclideanSpace.norm_eq]; simp [w₀]
  have hΔ₁ : finiteSumObj f w₀ - objInf (finiteSumObj f) = 2 := by
    rw [hinf, hobj_eq, sub_zero]
    change ‖w₀‖ ^ 2 / 2 = 2; rw [show ‖w₀‖ = 2 by simpa using hw₀_norm]; norm_num
  have hσStar : (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradient (f i) 0‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, hf0_grad, hf1_grad, zero_add, zero_sub, norm_neg, hc_norm, one_pow]
    norm_num
  have hballG' : ballMaxGradNorm f w₀ 0 ≤ 3 := by
    rw [ballMaxGradNorm_def]
    refine csSup_le ⟨‖gradient (f 0) 0‖, 0, by simp, 0, rfl⟩ ?_
    rintro r ⟨w, hw, i, rfl⟩
    have hw2 : ‖w‖ ≤ 2 := by
      rw [sub_zero] at hw; linarith [show ‖w₀‖ = 2 by simpa using hw₀_norm]
    fin_cases i <;> dsimp
    · rw [hf0_grad]; exact (norm_add_le w c).trans (by linarith [hc_norm])
    · rw [hf1_grad]; exact (norm_sub_le w c).trans (by linarith [hc_norm])
  let m : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  have hms : @MeasurableSingletonClass (Equiv.Perm (Fin 2)) m := ⟨fun _ ↦ trivial⟩
  refine ⟨f, ℓ, 1, 1, 1 / 2, 1, 1 / 100, w₀, 0, 4000, hlow, hsmooth, hvar, hconv, hmin,
    ⟨m, hms⟩, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · dsimp only [ℓ]
    refine ⟨?_, by rw [hΔ₁]; norm_num, by rw [hσStar, hw₀_norm]; norm_num,
      by rw [hw₀_norm]; norm_num⟩
    have hsq : Real.sqrt (1 / (2 : ℝ) + 1) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · dsimp only [ℓ]
    refine ⟨by norm_num, Real.le_sqrt_of_sq_le
      (by nlinarith [hballG', ballMaxGradNorm_nonneg f w₀ 0]), by rw [hw₀_norm]; norm_num⟩

end NonVacuity

end Papers.arxiv_2507_08913
