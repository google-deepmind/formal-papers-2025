module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scattering Conditions $(C_1)$, $(C_2)$, $(C_3)$ and Analytic Estimates

Formalization under standard Lean axioms of the scattering characterizations for rational
solutions to the 1D Half-Wave Maps (HWM) equation, following Section 2.1 of Gaspard Ohlmann,
"Scattering of Rational Solutions to the Half-Wave Maps Equation":
1. Elementary spin-norm, inverse-power integral, and ODE right-hand-side estimates.
2. Scattering conditions $(C_1)$, $(C_2)$, and $(C_3)$ (with and without distinct asymptotic
   speeds) and their equivalence $(C_1) \iff (C_2^{\mathrm{dist}}) \iff (C_3^{\mathrm{dist}})$.
3. Time-reversal symmetry, `atBot` scattering characterization, and time-shift lemmas.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate NNReal Topology
open Finset Filter

variable {N : ℕ}

/-! ### 1. Elementary Analytic and Spin-Norm Helpers -/

theorem norm_le_spinNorm (u : Fin 3 → ℂ) : ‖u‖ ≤ spinNorm u :=
  (pi_norm_le_iff_of_nonneg (spinNorm_nonneg u)).mpr fun i ↦ by
    rw [spinNorm_def, spinNormSq_def, ← Real.sqrt_sq (norm_nonneg (u i))]
    exact Real.sqrt_le_sqrt
      (single_le_sum (f := fun k : Fin 3 ↦ ‖u k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i))
theorem continuous_spinNorm : Continuous spinNorm := by
  have hsq : spinNormSq = fun u : Fin 3 → ℂ ↦ ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 + ‖u 2‖ ^ 2 :=
    funext fun u ↦ by simp [spinNormSq_def, Fin.sum_univ_three, add_assoc]
  exact Real.continuous_sqrt.comp (by rw [hsq]; fun_prop)
theorem norm_sub_le_norm_sub_conj {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖z - w‖ ≤ ‖z - conj w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im, sub_neg_eq_add]
  nlinarith
theorem norm_sub_conj_self {z : ℂ} (hz : 0 < z.im) : ‖z - conj z‖ = 2 * z.im := by
  rw [show z - conj z = ((2 * z.im : ℝ) : ℂ) * Complex.I from Complex.ext (by simp) (by simp; ring),
    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_pos (by linarith)]
private lemma sum_erase_le_cast_mul (j : Fin N) {c : ℝ} (hc : 0 ≤ c) :
    ∑ _k ∈ univ.erase j, c ≤ (N : ℝ) * c := by
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card (erase_subset _ _)).trans (by simp)) hc
theorem spinNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin 3 → ℂ) :
    spinNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spinNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]; exact (spinNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem spinNorm_inv_sum_le {x : Fin N → ℂ} {w : Fin N → Fin 3 → ℂ} {S d : ℝ} {z : ℂ}
    (hS : 0 ≤ S) (hd : 0 < d) (j : Fin N) (hf : ∀ k ∈ univ.erase j, d ≤ ‖z - x k‖)
    (hw : ∀ k, spinNorm (w k) ≤ S) :
    spinNorm (∑ k ∈ univ.erase j, ((z - x k)⁻¹) • w k) ≤ (N : ℝ) * S / d := by
  refine ((spinNorm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ S / d) fun k hk ↦ ?_).trans
    (sum_erase_le_cast_mul j (div_nonneg hS hd.le))).trans_eq (by ring)
  rw [spinNorm_smul, norm_inv]
  exact (mul_le_mul (inv_anti₀ hd (hf k hk)) (hw k) (spinNorm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem spinNorm_spinODERhs_le {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ} {S d : ℝ}
    (hS : 0 ≤ S) (hd : 0 < d) (hs : ∀ k, spinNorm (s k) ≤ S)
    (hx : ∀ j k, j ≠ k → d ≤ ‖x j - x k‖) (j : Fin N) :
    spinNorm (spinODERhs s x j) ≤ (2 * (N : ℝ) * S / d ^ 2) * spinNorm (s j) := by
  rw [spinODERhs_def, spinNorm_smul, show ‖(-2 : ℂ) * Complex.I‖ = 2 by simp]
  refine (mul_le_mul_of_nonneg_left ((spinNorm_sum_le _ _).trans
    ((sum_le_sum (g := fun _ ↦ S / d ^ 2 * spinNorm (s j)) fun k hk ↦ ?_).trans
      (sum_erase_le_cast_mul j
        (mul_nonneg (div_nonneg hS (sq_nonneg d)) (spinNorm_nonneg _))))) two_pos.le).trans_eq
    (by ring)
  rw [spinNorm_smul, norm_inv, norm_pow]
  exact (mul_le_mul (inv_anti₀ (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le (hx j k (ne_of_mem_erase hk).symm) 2)) ((spinNorm_crossProduct_le
    (s j) (s k)).trans (mul_le_mul_of_nonneg_left (hs k) (spinNorm_nonneg _)))
    (spinNorm_nonneg _) (by positivity)).trans_eq (by ring)

theorem norm_poleAccel_le {s : Fin N → Fin 3 → ℂ} {x : Fin N → ℂ} {S d : ℝ}
    (hS : 0 ≤ S) (hd : 0 < d) (hs : ∀ k, spinNorm (s k) ≤ S)
    (hx : ∀ j k, j ≠ k → d ≤ ‖x j - x k‖) (j : Fin N) :
    ‖-4 * ∑ k ∈ univ.erase j, dotProduct (s j) (s k) / (x j - x k) ^ 3‖ ≤
      4 * (N : ℝ) * S ^ 2 / d ^ 3 := by
  rw [norm_mul, norm_neg, show ‖(4 : ℂ)‖ = 4 by simp]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    ((sum_le_sum (g := fun _ ↦ S ^ 2 / d ^ 3) fun k hk ↦ ?_).trans
      (sum_erase_le_cast_mul j (by positivity)))) (by norm_num)).trans_eq (by ring)
  rw [norm_div, norm_pow]
  exact div_le_div₀ (sq_nonneg S) ((norm_dotProduct_le_spinNorm_mul _ _).trans <|
    (mul_le_mul (hs j) (hs k) (spinNorm_nonneg _) hS).trans_eq (sq S).symm)
    (pow_pos hd 3) (pow_le_pow_left₀ hd.le (hx j k (ne_of_mem_erase hk).symm) 3)

theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b τ : ℝ} (hτ : τ ∈ Set.Ico a b)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) τ) : HasDerivWithinAt f f' (Set.Ici τ) τ :=
  hf.mono_of_mem_nhdsWithin <| Filter.mem_of_superset
    (inter_mem_nhdsWithin (Set.Ici τ) (Iio_mem_nhds hτ.2)) fun _ ⟨h1, h2⟩ ↦ ⟨hτ.1.trans h1, h2.le⟩

private lemma hasDerivAt_inv_lin_pow (p : ℕ) {C D η t : ℝ} (hη : η ≠ 0) (ht : D + η * t ≠ 0) :
    HasDerivAt (fun τ ↦ -(C / ((p + 1 : ℝ) * η * (D + η * τ) ^ (p + 1))))
      (C / (D + η * t) ^ (p + 2)) t := by
  have hpow : HasDerivAt (fun τ ↦ (D + η * τ) ^ (p + 1))
      ((p + 1 : ℝ) * (D + η * t) ^ p * η) t := by
    simpa using ((hasDerivAt_const t D).fun_add ((hasDerivAt_id t).const_mul η)).fun_pow (p + 1)
  have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
  convert (((hpow.const_mul ((p + 1 : ℝ) * η)).inv
    (mul_ne_zero (mul_ne_zero hp1 hη) (pow_ne_zero _ ht))).const_mul C).neg using 1
  · ext τ; simp [div_eq_mul_inv]
  · rw [show (p + 2 : ℕ) = p + 1 + 1 from rfl, pow_succ _ (p + 1), pow_succ _ p]
    field_simp [hp1, hη, ht]

theorem norm_sub_le_of_deriv_le_inv_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) {f f' : ℝ → E} {a b C D η : ℝ} (hab : a ≤ b) (hη : 0 < η) (hpos : 0 < D + η * a)
    (hf : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt f (f' τ) (Set.Icc a b) τ)
    (hbd : ∀ τ ∈ Set.Icc a b, ‖f' τ‖ ≤ C / (D + η * τ) ^ (p + 2)) :
    ‖f b - f a‖ ≤ C / ((p + 1 : ℝ) * η * (D + η * a) ^ (p + 1)) -
      C / ((p + 1 : ℝ) * η * (D + η * b) ^ (p + 1)) := by
  let B t := C / ((p + 1 : ℝ) * η * (D + η * a) ^ (p + 1)) +
    -(C / ((p + 1 : ℝ) * η * (D + η * t) ^ (p + 1)))
  have hB : ∀ t ∈ Set.Icc a b, HasDerivAt B (C / (D + η * t) ^ (p + 2)) t := fun t ht ↦
    (hasDerivAt_inv_lin_pow p hη.ne' (show 0 < D + η * t by nlinarith [ht.1]).ne').const_add _
  simpa only [B, ← sub_eq_add_neg] using image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t ↦ f t - f a) (f' := f') (B := B) (B' := fun t ↦ C / (D + η * t) ^ (p + 2))
    (fun t ht ↦ (hf t ht).continuousWithinAt.sub continuousWithinAt_const)
    (fun t ht ↦ by simpa using (hasDerivWithinAt_Ici_of_Icc ht
      (hf t (Set.Ico_subset_Icc_self ht))).sub_const (f a))
    (by simp [B]) (fun t ht ↦ (hB t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht ↦ hbd t (Set.Ico_subset_Icc_self ht)) (Set.right_mem_Icc.mpr hab)

theorem hasDerivWithinAt_spinNorm {I : Set ℝ} {f : ℝ → Fin 3 → ℂ} {f' : Fin 3 → ℂ} {t : ℝ}
    (hf : HasDerivWithinAt f f' I t) (hne : f t ≠ 0) :
    HasDerivWithinAt (fun τ ↦ spinNorm (f τ))
      ((dotProduct (vecConj (f t)) f').re / spinNorm (f t)) I t := by
  have hsn : 0 < spinNorm (f t) := (spinNorm_pos_iff _).mpr hne
  have hsq : HasDerivWithinAt (fun τ ↦ spinNormSq (f τ))
      (2 * (dotProduct (vecConj (f t)) f').re) I t := by
    have hc : ∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ ‖f τ i‖ ^ 2)
        (2 * (conj (f t i) * f' i).re) I t := fun i ↦ by
      have hi := hasDerivWithinAt_pi.mp hf i
      convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hi).fun_pow 2).fun_add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hi).fun_pow 2) using 1
      · ext τ; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; rfl
      · simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]; ring
    convert HasDerivWithinAt.fun_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) ↦ hc i using 1 <;>
      [exact funext fun _ ↦ rfl; simp [dotProduct, vecConj_apply, mul_sum]]
  convert (Real.hasDerivAt_sqrt ((spinNormSq_pos_iff _).mpr hne).ne').comp_hasDerivWithinAt t hsq
    using 1 <;> [exact funext fun _ ↦ rfl; (rw [spinNorm_def]; field_simp [hsn.ne'])]

theorem abs_re_dotProduct_conj_div_le {u v : Fin 3 → ℂ} (hu : u ≠ 0) :
    |(dotProduct (vecConj u) v).re / spinNorm u| ≤ spinNorm v := by
  have hpos : 0 < spinNorm u := (spinNorm_pos_iff u).mpr hu
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact (Complex.abs_re_le_norm _).trans <| (norm_dotProduct_le_spinNorm_mul _ _).trans_eq
    (by rw [spinNorm_conj, mul_comm])

theorem hasDerivAt_inv_lin {C D η t : ℝ} (hη : η ≠ 0) (ht : D + η * t ≠ 0) :
    HasDerivAt (fun τ ↦ -(C / (η * (D + η * τ)))) (C / (D + η * t) ^ 2) t := by
  convert hasDerivAt_inv_lin_pow 0 hη ht (C := C) using 2; norm_num

theorem spinNorm_ge_of_deriv_le_inv_sq_mul {f f' : ℝ → Fin 3 → ℂ} {a b C D η : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C) (hη : 0 < η) (hpos : 0 < D + η * a)
    (hne : ∀ τ ∈ Set.Icc a b, f τ ≠ 0)
    (hf : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt f (f' τ) (Set.Icc a b) τ)
    (hbd : ∀ τ ∈ Set.Icc a b, spinNorm (f' τ) ≤ (C / (D + η * τ) ^ 2) * spinNorm (f τ)) :
    spinNorm (f a) * Real.exp (-(C / (η * (D + η * a)))) ≤ spinNorm (f b) := by
  let g t := -Real.log (spinNorm (f t))
  let g' t := -((dotProduct (vecConj (f t)) (f' t)).re / spinNormSq (f t))
  let B t := (-Real.log (spinNorm (f a)) + C / (η * (D + η * a))) + -(C / (η * (D + η * t)))
  have hDpos : ∀ t ∈ Set.Icc a b, 0 < D + η * t := fun t ht ↦ by nlinarith [ht.1]
  have hgd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt g (g' t) (Set.Icc a b) t := fun t ht ↦ by
    convert ((Real.hasDerivAt_log ((spinNorm_pos_iff _).mpr (hne t ht)).ne').comp_hasDerivWithinAt
      t (hasDerivWithinAt_spinNorm (hf t ht) (hne t ht))).neg using 1 <;>
      [exact funext fun _ ↦ rfl; (simp only [g', div_eq_mul_inv, ← spinNorm_sq, sq]; ring)]
  have hlog : g b ≤ B b := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hgd t ht).continuousWithinAt)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hgd t (Set.Ico_subset_Icc_self ht)))
    (by dsimp only [g, B]; linarith) (fun t ht ↦ ((hasDerivAt_inv_lin hη.ne'
      (hDpos t ht).ne').const_add _).continuousAt.continuousWithinAt)
    (fun t ht ↦ ((hasDerivAt_inv_lin hη.ne'
      (hDpos t (Set.Ico_subset_Icc_self ht)).ne').const_add _).hasDerivWithinAt)
    (fun t ht ↦ by
      have hm := Set.Ico_subset_Icc_self ht; have hsn := (spinNorm_pos_iff _).mpr (hne t hm)
      rw [show g' t = -((dotProduct (vecConj (f t)) (f' t)).re / spinNorm (f t)) /
          spinNorm (f t) by dsimp only [g']; rw [← spinNorm_sq, sq]; field_simp [hsn.ne']]
      exact (div_le_div_of_nonneg_right ((neg_le_abs _).trans
        (abs_re_dotProduct_conj_div_le (hne t hm))) hsn.le).trans
        ((div_le_iff₀ hsn).mpr (hbd t hm)))
    (Set.right_mem_Icc.mpr hab)
  have hexp := Real.exp_le_exp.mpr (show Real.log (spinNorm (f a)) - C / (η * (D + η * a)) ≤
      Real.log (spinNorm (f b)) by
    dsimp only [g, B] at hlog
    linarith [div_nonneg hC (mul_pos hη (hDpos b (Set.right_mem_Icc.mpr hab))).le])
  rwa [Real.exp_sub, Real.exp_log ((spinNorm_pos_iff _).mpr (hne a (Set.left_mem_Icc.mpr hab))),
    Real.exp_log ((spinNorm_pos_iff _).mpr (hne b (Set.right_mem_Icc.mpr hab))),
    div_eq_mul_inv, ← Real.exp_neg] at hexp

/-- Cauchy criterion for a function with $O(t^{-p})$ oscillation at $+\infty$. -/
theorem exists_tendsto_of_norm_sub_le_div_pow {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : ℝ → E} {T₀ M : ℝ} {p : ℕ} (hT₀ : 0 < T₀) (hM : 0 ≤ M) (hp : 0 < p)
    (hbd : ∀ t₁ t₂, T₀ ≤ t₁ → t₁ ≤ t₂ → ‖g t₂ - g t₁‖ ≤ M / t₁ ^ p) :
    ∃ L : E, Tendsto g atTop (𝓝 L) ∧ ∀ t ≥ T₀, ‖g t - L‖ ≤ M / t ^ p := by
  have hcauchy : Cauchy (atTop.map g) := Metric.cauchy_iff.mpr ⟨atTop_neBot.map _, fun ε hε ↦ by
    set T := max T₀ (max 1 (M / ε + 1))
    have hT0 : T₀ ≤ T := le_max_left _ _
    have hT1 : 1 ≤ T := (le_max_left 1 _).trans (le_max_right _ _)
    have hTbd : M / T ^ p < ε := by
      have hTp : T ≤ T ^ p := by simpa only [pow_one] using pow_le_pow_right₀ hT1 hp
      have hTM : M / ε < T :=
        (lt_add_one (M / ε)).trans_le ((le_max_right (1 : ℝ) _).trans (le_max_right T₀ _))
      rw [div_lt_iff₀ (pow_pos (zero_lt_one.trans_le hT1) p)]; nlinarith [(div_lt_iff₀ hε).mp hTM]
    refine ⟨g '' Set.Ici T, image_mem_map (Ici_mem_atTop T), ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; rw [dist_eq_norm]
    have hle u v (hu : T ≤ u) (huv : u ≤ v) : ‖g v - g u‖ < ε := (hbd u v (hT0.trans hu) huv)
      |>.trans_lt <| (div_le_div_of_nonneg_left hM (pow_pos (hT₀.trans_le hT0) p)
        (pow_le_pow_left₀ (hT₀.trans_le hT0).le hu p)).trans_lt hTbd
    rcases le_total x y with h | h <;> [rw [norm_sub_rev]; skip] <;>
      exact hle _ _ (by assumption) h⟩
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  refine ⟨L, hL, fun t ht ↦ ?_⟩; rw [norm_sub_rev]
  exact le_of_tendsto (hL.sub_const (g t)).norm
    (by filter_upwards [eventually_ge_atTop t] with s hs using hbd t s ht hs)

private lemma exists_tendsto_of_deriv_le_inv_pow {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [NormedSpace ℝ E] {g g' : ℝ → E} {T₀ C : ℝ} {p : ℕ} (hT₀ : 0 < T₀)
    (hC : 0 ≤ C) (hp : 0 < p + 1) (hg : ∀ t₁ t₂, T₀ ≤ t₁ → t₁ ≤ t₂ →
      ∀ τ ∈ Set.Icc t₁ t₂, HasDerivWithinAt g (g' τ) (Set.Icc t₁ t₂) τ)
    (hbd : ∀ τ ≥ T₀, ‖g' τ‖ ≤ C / τ ^ (p + 2)) :
    ∃ L : E, Tendsto g atTop (𝓝 L) ∧
      ∀ t ≥ T₀, ‖g t - L‖ ≤ (C / (p + 1 : ℝ)) / t ^ (p + 1) := by
  refine exists_tendsto_of_norm_sub_le_div_pow hT₀ (by positivity) hp fun t₁ t₂ ht₁ ht12 ↦ ?_
  have hres := norm_sub_le_of_deriv_le_inv_pow p (C := C) (D := 0) (η := 1) ht12 one_pos
    (by linarith) (hg t₁ t₂ ht₁ ht12)
    (fun τ hτ ↦ by simpa only [zero_add, one_mul] using hbd τ (ht₁.trans hτ.1))
  have ht2pos : 0 < t₂ := hT₀.trans_le (ht₁.trans ht12)
  exact hres.trans <| (sub_le_self _ (by positivity)).trans_eq <| by
    simp only [zero_add, one_mul]; field_simp [(by positivity : (p + 1 : ℝ) ≠ 0),
      (hT₀.trans_le ht₁).ne']

/-! ### 2. Scattering Conditions $(C_1)$, $(C_2)$, $(C_3)$ and Equivalences -/

/-- Scattering condition $(C_3)$: poles move asymptotically linearly with positive limiting
imaginary parts, spins converge, and canonical velocities converge to the asymptotic speeds. -/
def ScatteringConditionC3 (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) : Prop :=
  ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ), (∀ j, 0 < (xInf j).im) ∧
    (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
    (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
    (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ)))
theorem scatteringConditionC3_def (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) : ScatteringConditionC3 m₀ s x ↔
    ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ), (∀ j, 0 < (xInf j).im) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
      (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ))) := Iff.rfl
/-- Scattering condition $(C_3)$ strengthened with distinct asymptotic speeds. -/
def ScatteringConditionC3Distinct (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) : Prop :=
  ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ), Function.Injective v ∧
    (∀ j, 0 < (xInf j).im) ∧
    (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
    (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
    (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ)))
theorem scatteringConditionC3Distinct_def (m₀ : Fin 3 → ℝ) (s : ℝ → Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) : ScatteringConditionC3Distinct m₀ s x ↔
    ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ), Function.Injective v ∧
      (∀ j, 0 < (xInf j).im) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
      (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ))) := Iff.rfl
/-- Scattering condition $(C_1)$: linear pairwise separation of poles and bounded spins. -/
def ScatteringConditionC1 (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) : Prop :=
  ∃ (t₀ η S_bound : ℝ), 0 < η ∧ (∀ t > t₀, ∀ j k, j ≠ k → η * t ≤ ‖x t j - x t k‖) ∧
    (∀ t > t₀, ∀ j, spinNorm (s t j) ≤ S_bound)
theorem scatteringConditionC1_def (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) :
    ScatteringConditionC1 s x ↔ ∃ (t₀ η S_bound : ℝ), 0 < η ∧
      (∀ t > t₀, ∀ j k, j ≠ k → η * t ≤ ‖x t j - x t k‖) ∧
      (∀ t > t₀, ∀ j, spinNorm (s t j) ≤ S_bound) := Iff.rfl
/-- Scattering condition $(C_2)$: bounded deviation from linear poles and bounded spins. -/
def ScatteringConditionC2 (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) : Prop :=
  ∃ (v : Fin N → ℝ) (t₀ R S_bound : ℝ), 0 < t₀ ∧
    (∀ t > t₀, ∀ j, ‖x t j - ((v j * t : ℝ) : ℂ)‖ ≤ R) ∧
    (∀ t > t₀, ∀ j, spinNorm (s t j) ≤ S_bound)
theorem scatteringConditionC2_def (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) :
    ScatteringConditionC2 s x ↔ ∃ (v : Fin N → ℝ) (t₀ R S_bound : ℝ), 0 < t₀ ∧
      (∀ t > t₀, ∀ j, ‖x t j - ((v j * t : ℝ) : ℂ)‖ ≤ R) ∧
      (∀ t > t₀, ∀ j, spinNorm (s t j) ≤ S_bound) := Iff.rfl
/-- Scattering condition $(C_2)$ strengthened with distinct asymptotic speeds. -/
def ScatteringConditionC2Distinct (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) : Prop :=
  ∃ (v : Fin N → ℝ) (t₀ R S_bound : ℝ), Function.Injective v ∧ 0 < t₀ ∧
    (∀ t > t₀, ∀ j, ‖x t j - ((v j * t : ℝ) : ℂ)‖ ≤ R) ∧
    (∀ t > t₀, ∀ j, spinNorm (s t j) ≤ S_bound)
theorem scatteringConditionC2Distinct_def (s : ℝ → Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ) :
    ScatteringConditionC2Distinct s x ↔ ∃ (v : Fin N → ℝ) (t₀ R S_bound : ℝ),
      Function.Injective v ∧ 0 < t₀ ∧ (∀ t > t₀, ∀ j, ‖x t j - ((v j * t : ℝ) : ℂ)‖ ≤ R) ∧
      (∀ t > t₀, ∀ j, spinNorm (s t j) ≤ S_bound) := Iff.rfl
theorem scatteringConditionC3Distinct_imp_C3 {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (h : ScatteringConditionC3Distinct m₀ s x) :
    ScatteringConditionC3 m₀ s x := by
  rcases h with ⟨v, xInf, sInf, -, him, hx, hs, hv⟩; exact ⟨v, xInf, sInf, him, hx, hs, hv⟩
theorem scatteringConditionC2Distinct_imp_C2 {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (h : ScatteringConditionC2Distinct s x) : ScatteringConditionC2 s x := by
  rcases h with ⟨v, t₀, R, Sb, -, ht₀, hx, hs⟩; exact ⟨v, t₀, R, Sb, ht₀, hx, hs⟩

theorem scatteringConditionC3Distinct_imp_C2Distinct {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (h : ScatteringConditionC3Distinct m₀ s x) :
    ScatteringConditionC2Distinct s x := by
  obtain ⟨v, xInf, sInf, hinj, -, hx, hs, -⟩ := h
  let R := ∑ j : Fin N, (‖xInf j‖ + 1); let Sb := ∑ j : Fin N, (spinNorm (sInf j) + 1)
  obtain ⟨T, hT⟩ := eventually_atTop.mp <|
    (eventually_all.mpr fun j ↦ ((hx j).norm.eventually (ge_mem_nhds (lt_add_one _))).mono
      fun _ ht ↦ ht.trans (single_le_sum (f := fun k ↦ ‖xInf k‖ + 1)
        (fun k _ ↦ by linarith [norm_nonneg (xInf k)]) (mem_univ j))).and
    (eventually_all.mpr fun j ↦ ((continuous_spinNorm.continuousAt.tendsto.comp (hs j)).eventually
      (ge_mem_nhds (lt_add_one _))).mono fun _ ht ↦ ht.trans (single_le_sum
        (f := fun k ↦ spinNorm (sInf k) + 1)
        (fun k _ ↦ by linarith [spinNorm_nonneg (sInf k)]) (mem_univ j)))
  exact ⟨v, max T 1, R, Sb, hinj, zero_lt_one.trans_le (le_max_right _ _),
    fun t ht ↦ (hT t ((le_max_left _ _).trans ht.le)).1,
    fun t ht ↦ (hT t ((le_max_left _ _).trans ht.le)).2⟩

theorem scatteringConditionC2Distinct_imp_C1 {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (h : ScatteringConditionC2Distinct s x) : ScatteringConditionC1 s x := by
  obtain ⟨v, t₀, R, Sb, hinj, ht₀, hx, hs⟩ := h
  by_cases hne : (univ : Finset (Fin N)).offDiag.Nonempty
  · let δ := (univ : Finset (Fin N)).offDiag.inf' hne (fun p ↦ |v p.1 - v p.2|)
    have hδ : 0 < δ := (lt_inf'_iff hne).mpr fun p hp ↦
      abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ (mem_offDiag.mp hp).2.2 (hinj heq))
    refine ⟨max t₀ (4 * |R| / δ + 1), δ / 2, Sb, half_pos hδ, fun t ht j k hjk ↦ ?_,
      fun t ht ↦ hs t ((le_max_left _ _).trans_lt ht)⟩
    have ht0 : t₀ < t := (le_max_left _ _).trans_lt ht
    have hδ_le : δ ≤ |v j - v k| := inf'_le (f := fun p : Fin N × Fin N ↦ |v p.1 - v p.2|)
      (show (j, k) ∈ (univ : Finset (Fin N)).offDiag from
        mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩)
    have hnorm_v : |v j - v k| * t = ‖((v j * t : ℝ) : ℂ) - ((v k * t : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul,
        abs_of_pos (ht₀.trans ht0)]
    have htri : |v j - v k| * t ≤ ‖x t j - x t k‖ + 2 * R := by
      rw [hnorm_v, show ((v j * t : ℝ) : ℂ) - ((v k * t : ℝ) : ℂ) =
        (x t j - x t k) - (x t j - ((v j * t : ℝ) : ℂ)) + (x t k - ((v k * t : ℝ) : ℂ)) by ring]
      linarith [norm_add_le ((x t j - x t k) - (x t j - ((v j * t : ℝ) : ℂ)))
        (x t k - ((v k * t : ℝ) : ℂ)), norm_sub_le (x t j - x t k) (x t j - ((v j * t : ℝ) : ℂ)),
        hx t ht0 j, hx t ht0 k]
    nlinarith [le_abs_self R, show 4 * |R| < δ * t by
      rw [mul_comm δ t]
      exact (div_lt_iff₀ hδ).mp (by linarith [(le_max_right t₀ _).trans_lt ht])]
  · exact ⟨t₀, 1, Sb, one_pos, fun _ _ j k hjk ↦
      (hne ⟨(j, k), mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩⟩).elim, hs⟩

/-- For any rational HWM solution on $[t_{\mathrm{init}}, \infty)$, scattering condition $(C_1)$
implies distinct-speed scattering condition $(C_3)$. -/
theorem scattering_conditionC1_imp_C3Distinct {t_init : ℝ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolutionOn N (Set.Ici t_init) m₀ s x)
    (hC1 : ScatteringConditionC1 s x) : ScatteringConditionC3Distinct m₀ s x := by
  obtain ⟨t₀, η, Sb, hη, hsep, hs_bd⟩ := hC1
  let T₁ := max t_init (max t₀ 0) + 1; let S := max Sb 0; have hS : 0 ≤ S := le_max_right _ _
  have hT₁_t0 : t₀ < T₁ := by linarith [(le_max_left t₀ (0 : ℝ)).trans (le_max_right t_init _)]
  have hT₁_pos : 0 < T₁ := by linarith [(le_max_right t₀ (0 : ℝ)).trans (le_max_right t_init _)]
  have hmem : ∀ t ≥ T₁, t ∈ Set.Ici t_init :=
    fun _ ht ↦ (by linarith [le_max_left t_init (max t₀ 0)] : t_init ≤ T₁).trans ht
  have hsub {t₁ t₂} (ht₁ : T₁ ≤ t₁) : Set.Icc t₁ t₂ ⊆ Set.Ici t_init :=
    fun _ hτ ↦ hmem _ (ht₁.trans hτ.1)
  have hsep' t (ht : T₁ ≤ t) := hsep t (hT₁_t0.trans_le ht)
  have hs' t (ht : T₁ ≤ t) j : spinNorm (s t j) ≤ S :=
    (hs_bd t (hT₁_t0.trans_le ht) j).trans (le_max_left _ _)
  let Cv := 4 * (N : ℝ) * S ^ 2 / η ^ 3
  have hv_lim : ∀ j, ∃ vC : ℂ, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 vC) ∧
      ∀ t ≥ T₁, ‖poleVelocity m₀ (s t) (x t) j - vC‖ ≤ (Cv / 2) / t ^ 2 := fun j ↦ by
    simpa only [Nat.cast_one, one_add_one_eq_two] using exists_tendsto_of_deriv_le_inv_pow
      (p := 1) hT₁_pos (by positivity) (by norm_num) (fun t₁ _ ht₁ _ τ hτ ↦
        (hasDerivWithinAt_poleVelocity hsol (uniqueDiffOn_Ici t_init) (hsub ht₁ hτ) j).mono
          (hsub ht₁)) (fun τ hτ ↦ (norm_poleAccel_le hS (mul_pos hη (hT₁_pos.trans_le hτ))
        (hs' τ hτ) (hsep' τ hτ) j).trans_eq (by
          dsimp only [Cv]; field_simp [hη.ne', (hT₁_pos.trans_le hτ).ne']))
  choose vC hvC_lim hvC_err using hv_lim
  have hx_lim : ∀ j, ∃ xInf, Tendsto (fun t ↦ x t j - vC j * (t : ℂ)) atTop (𝓝 xInf) := fun j ↦
    (exists_tendsto_of_deriv_le_inv_pow (p := 0) hT₁_pos (by positivity : 0 ≤ Cv / 2) one_pos
      (fun t₁ _ ht₁ _ τ hτ ↦ ((hsol.hasDerivWithinAt_pole (uniqueDiffOn_Ici t_init)
        (hsub ht₁ hτ) j).mono (hsub ht₁)).fun_sub (by simpa using
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt τ
            (hasDerivWithinAt_id τ (Set.Icc t₁ _))).const_mul (vC j)))
      (fun τ hτ ↦ by simpa using hvC_err j τ hτ)).imp fun _ h ↦ h.1
  choose xInf hxInf_lim using hx_lim
  have hvC_im : ∀ j, (vC j).im = 0 := fun j ↦ by
    have hx_div : Tendsto (fun t ↦ (x t j).im / t) atTop (𝓝 0) := squeeze_zero'
      (by filter_upwards [eventually_ge_atTop T₁] with t ht
          exact div_nonneg ((hsol.constraints t (hmem t ht)).2.1 j).le (hT₁_pos.trans_le ht).le)
      (by filter_upwards [eventually_ge_atTop T₁] with t ht
          exact div_le_div_of_nonneg_right ((single_le_sum
            (fun k _ ↦ ((hsol.constraints t (hmem t ht)).2.1 k).le) (mem_univ j)).trans_eq
            (sum_pole_im_const hsol (uniqueDiffOn_Ici t_init) (convex_Ici t_init) (hmem t ht)
              (hmem T₁ le_rfl))) (hT₁_pos.trans_le ht).le)
      (by simpa only [mul_zero, div_eq_mul_inv] using
        (tendsto_const_nhds (x := ∑ k : Fin N, (x T₁ k).im)).mul tendsto_inv_atTop_zero)
    have hsub_div : Tendsto (fun t ↦ (x t j - vC j * (t : ℂ)).im / t) atTop (𝓝 0) := by
      simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using
        (Complex.continuous_im.continuousAt.tendsto.comp (hxInf_lim j)).mul tendsto_inv_atTop_zero
    exact tendsto_nhds_unique tendsto_const_nhds <| ((hx_div.sub hsub_div).congr' <| by
      filter_upwards [eventually_ge_atTop T₁] with t ht
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
      field_simp [(hT₁_pos.trans_le ht).ne']; ring).trans (by norm_num)
  let v : Fin N → ℝ := fun j ↦ (vC j).re
  have hvC_eq : ∀ j, vC j = (v j : ℂ) := fun j ↦ Complex.ext rfl (by simp [hvC_im j])
  have hv_mul (j : Fin N) (t : ℝ) : vC j * (t : ℂ) = ((v j * t : ℝ) : ℂ) := by
    rw [hvC_eq j, Complex.ofReal_mul]
  have hv_inj : Function.Injective v := fun j k hjk ↦ by
    by_contra hne; have hveq : vC j = vC k := by rw [hvC_eq j, hvC_eq k, hjk]
    obtain ⟨T, hT⟩ := eventually_atTop.mp <|
      (((hxInf_lim j).sub (hxInf_lim k)).norm).eventually (gt_mem_nhds (lt_add_one _))
    let t := max T (max T₁ ((‖xInf j - xInf k‖ + 1) / η + 1))
    have h2 := hsep' t ((le_max_left _ _).trans (le_max_right _ _)) j k hne
    rw [show x t j - x t k = (x t j - vC j * (t : ℂ)) - (x t k - vC k * (t : ℂ)) by
      rw [hveq]; ring] at h2
    linarith [hT t (le_max_left _ _), show ‖xInf j - xInf k‖ + 1 < η * t by
      rw [mul_comm]; exact (div_lt_iff₀ hη).mp (lt_of_lt_of_le (lt_add_one _)
        ((le_max_right _ _).trans (le_max_right _ _))),
      norm_sub_le (x t j - vC j * (t : ℂ) - (x t k - vC k * (t : ℂ))) (xInf j - xInf k)]
  let Cs := 2 * (N : ℝ) * S ^ 2 / η ^ 2
  have hs_lim : ∀ j, ∃ sInf, Tendsto (fun t ↦ s t j) atTop (𝓝 sInf) := fun j ↦
    (exists_tendsto_of_deriv_le_inv_pow (p := 0) hT₁_pos (by positivity : 0 ≤ Cs) one_pos
      (fun t₁ _ ht₁ _ τ hτ ↦
        (hsol.hasDerivWithinAt_spin (uniqueDiffOn_Ici t_init) (hsub ht₁ hτ) j).mono (hsub ht₁))
      (fun τ hτ ↦ ((norm_le_spinNorm _).trans (spinNorm_spinODERhs_le hS
        (mul_pos hη (hT₁_pos.trans_le hτ)) (hs' τ hτ) (hsep' τ hτ) j)).trans <|
        (mul_le_mul_of_nonneg_left (hs' τ hτ j) (by positivity)).trans_eq <| by
          dsimp only [Cs]; field_simp [hη.ne', (hT₁_pos.trans_le hτ).ne'])).imp fun _ h ↦ h.1
  choose sInf hsInf_lim using hs_lim
  have hsInf_pos : ∀ j, 0 < spinNorm (sInf j) := fun j ↦ by
    let Ck := 2 * (N : ℝ) * S / η ^ 2
    have hge := ge_of_tendsto (continuous_spinNorm.continuousAt.tendsto.comp (hsInf_lim j)) <| by
      filter_upwards [eventually_ge_atTop T₁] with t ht
      simpa only [zero_add, one_mul, Function.comp_def] using spinNorm_ge_of_deriv_le_inv_sq_mul
        (C := Ck) (D := 0) (η := 1) ht (by positivity : 0 ≤ Ck) one_pos (by linarith)
        (fun τ hτ ↦ hsol.spin_ne_zero τ (hsub le_rfl hτ) j)
        (fun τ hτ ↦ (hsol.hasDerivWithinAt_spin (uniqueDiffOn_Ici t_init)
          (hsub le_rfl hτ) j).mono (hsub le_rfl))
        (fun τ hτ ↦ (spinNorm_spinODERhs_le hS (mul_pos hη (hT₁_pos.trans_le hτ.1)) (hs' τ hτ.1)
          (hsep' τ hτ.1) j).trans_eq <| by
            dsimp only [Ck]; simp only [zero_add, one_mul]
            field_simp [hη.ne', (hT₁_pos.trans_le hτ.1).ne'])
    exact lt_of_lt_of_le (mul_pos ((spinNorm_pos_iff _).mpr
      (hsol.spin_ne_zero T₁ (hmem T₁ le_rfl) j)) (Real.exp_pos _)) hge
  have hxInf_im : ∀ j, 0 < (xInf j).im := fun j ↦ by
    have hineq : ∀ t ≥ T₁, spinNorm (s t j) ≤
        2 * (x t j).im * (1 + 2 * (N : ℝ) * S / (η * t)) := fun t ht ↦ by
      obtain ⟨hm₀, him, -, -, hsb⟩ := hsol.constraints t (hmem t ht)
      have htpos := hT₁_pos.trans_le ht
      let Rf := vecReal m₀ + (∑ k ∈ univ.erase j, ((x t j - x t k)⁻¹) • s t k) +
        ∑ k ∈ univ.erase j, ((x t j - conj (x t k))⁻¹) • vecConj (s t k)
      have hnorm_lhs : spinNormSq (s t j) / (2 * (x t j).im) = ‖dotProduct (s t j) Rf‖ := by
        have h0 : dotProduct (s t j) Rf +
            dotProduct (s t j) (((x t j - conj (x t j))⁻¹) • vecConj (s t j)) = 0 := by
          rw [← dotProduct_add]; convert hsb j using 2
          rw [spinFieldAt_def, ← add_sum_erase _ _ (mem_univ j)]; simp only [Rf]; abel
        rw [dotProduct_smul, smul_eq_mul, dotProduct_vecConj_self] at h0
        have h := congr_arg norm (eq_neg_of_add_eq_zero_right h0)
        rwa [norm_neg, norm_mul, norm_inv, norm_sub_conj_self (him j), Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (spinNormSq_nonneg _), inv_mul_eq_div] at h
      have hR_le : spinNorm Rf ≤ 1 + 2 * (N : ℝ) * S / (η * t) := by
        change spinNorm (_ + _ + _) ≤ _
        linarith [spinNorm_add_le (vecReal m₀ + ∑ k ∈ univ.erase j, ((x t j - x t k)⁻¹) • s t k)
          (∑ k ∈ univ.erase j, ((x t j - conj (x t k))⁻¹) • vecConj (s t k)),
          spinNorm_add_le (vecReal m₀) (∑ k ∈ univ.erase j, ((x t j - x t k)⁻¹) • s t k),
          show spinNorm (vecReal m₀) = 1 by
            rw [spinNorm_def, spinNormSq_vecReal, hm₀, Real.sqrt_one],
          spinNorm_inv_sum_le hS (mul_pos hη htpos) j
            (fun k hk ↦ hsep' t ht j k (ne_of_mem_erase hk).symm) (hs' t ht),
          spinNorm_inv_sum_le (x := fun k ↦ conj (x t k)) (w := fun k ↦ vecConj (s t k)) hS
            (mul_pos hη htpos) j (fun k hk ↦ (hsep' t ht j k (ne_of_mem_erase hk).symm).trans
              (norm_sub_le_norm_sub_conj (him j) (him k)))
            (fun k ↦ by simpa only [spinNorm_conj] using hs' t ht k),
          show (N : ℝ) * S / (η * t) + (N : ℝ) * S / (η * t) = 2 * (N : ℝ) * S / (η * t) by ring]
      have hmain : spinNormSq (s t j) / (2 * (x t j).im) ≤
          spinNorm (s t j) * (1 + 2 * (N : ℝ) * S / (η * t)) := hnorm_lhs ▸
        (norm_dotProduct_le_spinNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left hR_le (spinNorm_nonneg _))
      rw [← spinNorm_sq, sq, mul_div_assoc] at hmain
      linarith [(div_le_iff₀ (mul_pos two_pos (him j))).mp (le_of_mul_le_mul_left hmain
        ((spinNorm_pos_iff _).mpr (hsol.spin_ne_zero t (hmem t ht) j)))]
    have hlim_r : Tendsto (fun t ↦ 2 * (x t j).im * (1 + 2 * (N : ℝ) * S / (η * t))) atTop
        (𝓝 (2 * (xInf j).im)) := by
      have him_t : Tendsto (fun t ↦ (x t j).im) atTop (𝓝 (xInf j).im) :=
        (Complex.continuous_im.continuousAt.tendsto.comp (hxInf_lim j)).congr fun t ↦ by
          simp [hv_mul j t]
      simpa only [mul_one, add_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).mul him_t).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).add (((tendsto_const_nhds (x := 2 * (N : ℝ) * S / η)
          |>.div_atTop tendsto_id)).congr fun t ↦ by rw [div_div]; rfl))
    linarith [le_of_tendsto_of_tendsto (continuous_spinNorm.continuousAt.tendsto.comp
      (hsInf_lim j)) hlim_r (by
        filter_upwards [eventually_ge_atTop T₁] with t ht; exact hineq t ht), hsInf_pos j]
  exact ⟨v, xInf, sInf, hv_inj, hxInf_im, fun j ↦ (hxInf_lim j).congr fun t ↦ by rw [hv_mul j t],
    hsInf_lim, fun j ↦ hvC_eq j ▸ hvC_lim j⟩

theorem IsRationalHWMSolutionOn.mono {I J : Set ℝ} {m₀ : Fin 3 → ℝ}
    {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolutionOn N J m₀ s x)
    (hIJ : I ⊆ J) : IsRationalHWMSolutionOn N I m₀ s x :=
  ⟨fun _ h ↦ hsol.constraints _ (hIJ h), fun _ h ↦ hsol.spin_ne_zero _ (hIJ h),
   fun _ h j ↦ (hsol.s_diff _ (hIJ h) j).mono hIJ,
   fun _ h j ↦ (hsol.x_diff _ (hIJ h) j).mono hIJ, fun _ h u ↦ (hsol.pde _ (hIJ h) u).mono hIJ⟩

theorem IsRationalHWMSolution.on_Ici {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (t₀ : ℝ) :
    IsRationalHWMSolutionOn N (Set.Ici t₀) m₀ s x := hsol.mono (Set.subset_univ _)

/-- Equivalence of $(C_1)$, distinct-speed $(C_2)$, and distinct-speed $(C_3)$ on
$[t_{\mathrm{init}}, \infty)$. -/
theorem scattering_conditions_equiv {t_init : ℝ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolutionOn N (Set.Ici t_init) m₀ s x) :
    (ScatteringConditionC1 s x ↔ ScatteringConditionC2Distinct s x) ∧
    (ScatteringConditionC2Distinct s x ↔ ScatteringConditionC3Distinct m₀ s x) :=
  ⟨⟨fun h ↦ scatteringConditionC3Distinct_imp_C2Distinct
      (scattering_conditionC1_imp_C3Distinct hsol h), scatteringConditionC2Distinct_imp_C1⟩,
   ⟨fun h ↦ scattering_conditionC1_imp_C3Distinct hsol
      (scatteringConditionC2Distinct_imp_C1 h), scatteringConditionC3Distinct_imp_C2Distinct⟩⟩

/-- Global-in-time specialization of `scattering_conditions_equiv`. -/
theorem scattering_conditions_equiv_global {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) :
    (ScatteringConditionC1 s x ↔ ScatteringConditionC2Distinct s x) ∧
    (ScatteringConditionC2Distinct s x ↔ ScatteringConditionC3Distinct m₀ s x) :=
  scattering_conditions_equiv (hsol.on_Ici 0)

private lemma spinFieldAt_neg (m₀ : Fin 3 → ℝ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (j : Fin N) : spinFieldAt (-m₀) (fun k ↦ -s k) x j = -spinFieldAt m₀ s x j := by
  rw [spinFieldAt_def, spinFieldAt_def]; simp only [vecConj_neg, smul_neg, sum_neg_distrib]
  ext r; simp only [Pi.neg_apply, Pi.add_apply, vecReal_apply, Complex.ofReal_neg]; ring

/-- Time-reversal symmetry under $(\mathbf{m}_0, \mathbf{s}, t) \mapsto
(-\mathbf{m}_0, -\mathbf{s}, -t)$. -/
theorem isRationalHWMSolution_timeReverse {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) :
    IsRationalHWMSolution N (-m₀) (fun t j ↦ -s (-t) j) (fun t j ↦ x (-t) j) := by
  have hs t j : HasDerivAt (fun τ ↦ -s (-τ) j) (spinODERhs (fun k ↦ -s (-t) k) (x (-t)) j) t := by
    convert ((hsol.hasDerivAt_spin (-t) j).scomp t (hasDerivAt_neg t)).neg using 1 <;>
      [rfl; simp only [spinODERhs_def, map_neg, LinearMap.neg_apply, neg_neg, neg_smul, one_smul]]
  have hx t j : HasDerivAt (fun τ ↦ x (-τ) j)
      (poleVelocity (-m₀) (fun k ↦ -s (-t) k) (x (-t)) j) t := by
    convert (hsol.hasDerivAt_pole (-t) j).scomp t (hasDerivAt_neg t) using 1 <;> [rfl;
      (rw [poleVelocity_def, poleVelocity_def, spinNormSq_neg, vecConj_neg, map_neg, map_neg,
        LinearMap.neg_apply, neg_neg, spinFieldAt_neg, dotProduct_neg, neg_smul, one_smul]; ring)]
  exact (isRationalHWMSolutionOn_iff_ode uniqueDiffOn_univ (fun t _ ↦ by
      obtain ⟨hm₀, him, hinj, hss, hsb⟩ := hsol.constraints (-t) (Set.mem_univ _)
      exact ⟨by simp [hm₀], him, hinj, fun j ↦ by simp [hss j],
        fun j ↦ by rw [spinFieldAt_neg, neg_dotProduct, dotProduct_neg, neg_neg, hsb j]⟩)
    (fun t _ j ↦ neg_ne_zero.mpr (hsol.spin_ne_zero (-t) (Set.mem_univ _) j))
    (fun t _ j ↦ (hs t j).differentiableAt.differentiableWithinAt)
    (fun t _ j ↦ (hx t j).differentiableAt.differentiableWithinAt)).mpr
    fun t _ j ↦ ⟨(hs t j).hasDerivWithinAt, (hx t j).hasDerivWithinAt⟩

/-- Backward-time (`atBot`) counterpart of `scattering_conditionC1_imp_C3Distinct`. -/
theorem scattering_conditionC1_imp_C3_atBot {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (hC1_bot : ∃ (t₀ η S_bound : ℝ), 0 < η ∧
      (∀ t < t₀, ∀ j k, j ≠ k → η * (-t) ≤ ‖x t j - x t k‖) ∧
      (∀ t < t₀, ∀ j, spinNorm (s t j) ≤ S_bound)) :
    ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ),
      Function.Injective v ∧ (∀ j, 0 < (xInf j).im) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atBot (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atBot (𝓝 (sInf j))) ∧
      (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atBot (𝓝 (v j : ℂ))) := by
  obtain ⟨t₀, η, Sb, hη, hsep, hs_bd⟩ := hC1_bot
  obtain ⟨v', xInf, sInf', hv'_inj, hxInf_im, hx_lim, hs_lim, hv_lim⟩ :=
    scattering_conditionC1_imp_C3Distinct ((isRationalHWMSolution_timeReverse hsol).on_Ici 0)
      ⟨-t₀, η, Sb, hη, fun t ht j k hjk ↦ by simpa using hsep (-t) (by linarith) j k hjk,
       fun t ht j ↦ by simpa using hs_bd (-t) (by linarith) j⟩
  refine ⟨fun j ↦ -v' j, xInf, fun j ↦ -sInf' j, fun j k h ↦ hv'_inj (neg_inj.mp h), hxInf_im,
    fun j ↦ ((hx_lim j).comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp [neg_mul],
    fun j ↦ (((hs_lim j).neg).comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp, fun j ↦ ?_⟩
  have h := ((hv_lim j).neg).comp tendsto_neg_atBot_atTop; rw [← Complex.ofReal_neg] at h
  exact h.congr fun t ↦ by
    simp only [Function.comp_def, neg_neg, poleVelocity_def, spinNormSq_neg, vecConj_neg, map_neg,
      LinearMap.neg_apply, spinFieldAt_neg, dotProduct_neg]; ring

/-- Shift a rational HWM solution on $[t_0, \infty)$ to $[0, \infty)$. -/
theorem isRationalHWMSolutionOn_shift {t₀ : ℝ} {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolutionOn N (Set.Ici t₀) m₀ s x) :
    IsRationalHWMSolutionNonneg N m₀ (fun t ↦ s (t₀ + t)) (fun t ↦ x (t₀ + t)) := by
  have hm : Set.MapsTo (t₀ + ·) (Set.Ici 0) (Set.Ici t₀) :=
    fun _ h ↦ show t₀ ≤ t₀ + _ by linarith [Set.mem_Ici.mp h]
  have hl t : HasDerivWithinAt (t₀ + ·) 1 (Set.Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Set.Ici 0)).const_add t₀
  have hs t (ht : t ∈ Set.Ici 0) j : HasDerivWithinAt (fun τ ↦ s (t₀ + τ) j)
      (spinODERhs (s (t₀ + t)) (x (t₀ + t)) j) (Set.Ici 0) t := by
    simpa [Function.comp_def] using
      (hsol.hasDerivWithinAt_spin (uniqueDiffOn_Ici t₀) (hm ht) j).scomp t (hl t) hm
  have hx t (ht : t ∈ Set.Ici 0) j : HasDerivWithinAt (fun τ ↦ x (t₀ + τ) j)
      (poleVelocity m₀ (s (t₀ + t)) (x (t₀ + t)) j) (Set.Ici 0) t := by
    simpa [Function.comp_def] using
      (hsol.hasDerivWithinAt_pole (uniqueDiffOn_Ici t₀) (hm ht) j).scomp t (hl t) hm
  exact (isRationalHWMSolutionOn_iff_ode (uniqueDiffOn_Ici 0)
    (fun _ h ↦ hsol.constraints _ (hm h)) (fun _ h ↦ hsol.spin_ne_zero _ (hm h))
    (fun t h j ↦ (hs t h j).differentiableWithinAt)
    (fun t h j ↦ (hx t h j).differentiableWithinAt)).mpr fun t h j ↦ ⟨hs t h j, hx t h j⟩

/-- Derive `ScatteringConditionC1 s x` from linear separation and spin bounds on
$[t_0, \infty)$. -/
theorem scattering_conditionC1_of_Ici {t₀ η S_bound : ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hη : 0 < η)
    (hsep : ∀ t ≥ 0, ∀ j k, j ≠ k → η * t ≤ ‖x (t₀ + t) j - x (t₀ + t) k‖)
    (hs : ∀ t ≥ 0, ∀ j, spinNorm (s (t₀ + t) j) ≤ S_bound) : ScatteringConditionC1 s x :=
  ⟨max t₀ (2 * |t₀| + 1), η / 2, S_bound, half_pos hη, fun t ht j k hjk ↦ by
    have ht0 : 0 ≤ t - t₀ := by linarith [(le_max_left _ _).trans_lt ht]
    have ht2 : t / 2 ≤ t - t₀ := by linarith [(le_max_right _ _).trans_lt ht, le_abs_self t₀]
    have h1 := hsep (t - t₀) ht0 j k hjk; rw [show t₀ + (t - t₀) = t by ring] at h1
    exact (show η / 2 * t ≤ η * (t - t₀) by nlinarith).trans h1, fun t ht j ↦ by
    simpa [show t₀ + (t - t₀) = t by ring] using
      hs (t - t₀) (by linarith [(le_max_left _ _).trans_lt ht]) j⟩

end Papers.arxiv_2502_08604
