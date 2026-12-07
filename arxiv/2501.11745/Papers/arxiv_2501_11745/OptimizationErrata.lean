module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu S. Tharakan, Hayssam Dahrouj,
   Nour Kouzayha, Hesham ElSawy, Tareq Y. Al-Naffouri, "Personalized Federated Learning for
   Cellular VR: Online Learning and Dynamic Caching", arXiv:2501.11745 (v2),
   https://arxiv.org/abs/2501.11745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11745.ErrataCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formal Counterexamples for Optimization & Delay Errata (`README.md#formalization-notes`, Items
4–8)

Provides compiling, standard-Lean-axioms counterexamples under standing assumptions corresponding
1:1 to Items 4–8 of `README.md#formalization-notes` (Lemma 2 domain and scaling,
Assumptions 4–6 Lipschitz vs. gradient smoothness, Algorithm 1 `φ`-projection and `ℓ₁`-vs-`ℓ₂`
projection mismatches, Appendix B multi-BS cross-term and weight drops, Theorem 2 stationarity
threshold and `Q* - Q₀` sign, and Theorem 3 / Appendix C exponential inequality reversal).

## Main declarations

* `Papers.«arxiv-2501.11745».erratum_lemma2_outside_domain_false`,
  `Papers.«arxiv-2501.11745».erratum_lemma2_scaled_pi_gt_one_false`:
  counterexamples to Lemma 2 (`\label{lm:gradient}`) when `x ∉ K` or under literal Eq. (406)
  `π`-scaling with `π > 1`.
* `Papers.«arxiv-2501.11745».erratum_assumptions4_6_lipschitz_not_smooth_false`:
  `C¹` globally `1`-Lipschitz counterexample refuting `1`-smoothness (`TauCeti.HasLipschitzGrad 1`)
  and the Appendix B Eq. (852) quadratic descent bound.
* `Papers.«arxiv-2501.11745».erratum_eq844_simplex_weight_drop_false`,
  `Papers.«arxiv-2501.11745».erratum_eq819_heterogeneous_cross_terms_false`:
  counterexamples to Appendix B Eq. (844) simplex-weight dropping and Eq. (819) quadratic /
  heterogeneous-gradient cross-term drops.
* `Papers.«arxiv-2501.11745».erratum_alg1_phi_projection_breaks_descent_false`,
  `Papers.«arxiv-2501.11745».erratum_alg1_l1_vs_l2_projection_mismatch`:
  counterexamples to Algorithm 1 Eq. (345) / Eq. (380) `φ`-projection under `‖g_φ‖₁` descent
  and non-unique `ℓ₁` `argmin` vs. `Optimization.convexProj` (`ℓ₂`) in Lemma 2.
* `Papers.«arxiv-2501.11745».erratum_thm2_negative_stationarity_coeff_false`,
  `Papers.«arxiv-2501.11745».erratum_thm2_qstar_minus_q0_sign_false`:
  counterexamples to negative `dpflStationarityTerm` coefficients below `T = (δ / 2)^2` and
  the literal `Q* - Q₀` sign in Theorem 2 Eq. (430) / Theorem 3 Eq. (514).
* `Papers.«arxiv-2501.11745».erratum_thm3_exp_ineq_reversed`,
  `Papers.«arxiv-2501.11745».erratum_thm3_literal_eq513_false`,
  `Papers.«arxiv-2501.11745».erratum_thm3_literal_eq513_nonempty_outage_false`:
  strict reversal `1 - x < exp(-x)` for `x > 0` (Appendix C Eqs. (937)–(938)) and full
  counterexamples to the literal Theorem 3 Eq. (513) bound.

## Source correspondence

* `single_main.tex` (`arXiv:2501.11745v2`), Algorithm 1
  (`\label{alg:depe_fl_algo}`, Eqs. (345)–(381)), Assumptions 4–6 (lines 398–403),
  Definition 5 (Eq. (406)), Lemma 2 (`\label{lm:gradient}`), Theorem 2 (`\label{thm:guarant}`),
  Theorem 3 (`\label{thm:guarant_delay}`, Eq. (513)), and Appendices B–C (lines 802–941).

## Formalization notes

See `README.md#formalization-notes` (Items 4–8) for full collegial prose documentation.
-/

@[expose] public section

open Filter Finset MeasureTheory PaperLib Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2501_11745

/-! ### Formal Counterexamples for `README.md#formalization-notes` Items 4–8 (Standard Lean Axioms
Only) -/

section ErrataCounterexamplesPart2

/-- **ERRATA Item 4(a) (Lemma 2 `\label{lm:gradient}`, missing `x ∈ K`)**:
When `x ∉ K` (`K = {0} ⊆ ℝ`, `x = 1`),
`⟪g x, projectedGradient K 1 g x⟫ < ‖projectedGradient K 1 g x‖ ^ 2`. -/
theorem erratum_lemma2_outside_domain_false :
    let K : Set ℝ := {0}
    let g : ℝ → ℝ := fun _ ↦ -1
    inner ℝ (g 1) (projectedGradient K 1 g 1) < ‖projectedGradient K 1 g 1‖ ^ 2 := by
  have hproj : Optimization.convexProj ({0} : Set ℝ) (1 - (1 : ℝ) • (-1 : ℝ)) = 0 :=
    Optimization.convexProj_mem ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0) _
  simp only [projectedGradient_def, hproj]
  norm_num

/-- **ERRATA Item 4(b) (Definition 5 / Lemma 2, `π` vs `1/π` scaling for `π > 1`)**:
Even on `x = 1 ∈ K = [0, 1]`, the literal Eq. (406) `scaledProjectedGradient` violates Lemma 2 when
`π = 2 > 1`: `⟪g 1, scaledProjectedGradient K 2 g 1⟫ = 2 < 4 = ‖scaledProjectedGradient K 2 g 1‖^2`.
-/
theorem erratum_lemma2_scaled_pi_gt_one_false :
    let K : Set ℝ := Set.Icc 0 1
    let g : ℝ → ℝ := fun _ ↦ 1
    (1 : ℝ) ∈ K ∧
    inner ℝ (g 1) (scaledProjectedGradient K 2 g 1) <
      ‖scaledProjectedGradient K 2 g 1‖ ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  have hproj : Optimization.convexProj (Set.Icc (0 : ℝ) 1) (1 - (2 : ℝ) • (1 : ℝ)) = 0 := by
    symm
    rw [Optimization.eq_convexProj_iff_inner_le_zero ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1)]
    refine ⟨by norm_num, fun y hy ↦ ?_⟩
    simp only [sub_zero, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    nlinarith [hy.1]
  simp only [scaledProjectedGradient_def, hproj]
  norm_num

/-- **ERRATA Item 5 (Assumptions 4–6 Lipschitz vs. Smoothness)**:
`f x = √(x^2 + (1/10)^2)` is everywhere `C¹` and globally `1`-Lipschitz (`|f x - f y| ≤ |x - y|`),
yet it is NOT `1`-smooth (`¬ TauCeti.HasLipschitzGrad 1 f g`) and violates the Appendix B Eq. (852)
quadratic descent upper bound at `δ = 1`. -/
theorem erratum_assumptions4_6_lipschitz_not_smooth_false :
    let f : ℝ → ℝ := fun x ↦ Real.sqrt (x ^ 2 + (1 / 10 : ℝ) ^ 2)
    let g : ℝ → ℝ := fun x ↦ x / Real.sqrt (x ^ 2 + (1 / 10 : ℝ) ^ 2)
    (∀ x : ℝ, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    (∀ x y : ℝ, |f x - f y| ≤ 1 * |x - y|) ∧
    ¬ TauCeti.HasLipschitzGrad 1 f g ∧
    f 0 + inner ℝ (g 0) ((1 / 10 : ℝ) - 0) + (1 / 2 : ℝ) * ‖(1 / 10 : ℝ) - 0‖ ^ 2 < f (1 / 10) := by
  let f : ℝ → ℝ := fun x ↦ Real.sqrt (x ^ 2 + (1 / 10 : ℝ) ^ 2)
  let g : ℝ → ℝ := fun x ↦ x / Real.sqrt (x ^ 2 + (1 / 10 : ℝ) ^ 2)
  have hpos_inner : ∀ x : ℝ, 0 < x ^ 2 + (1 / 10 : ℝ) ^ 2 := fun x ↦ by positivity
  have hdiff : ∀ x : ℝ, HasFDerivAt f (innerSL ℝ (g x)) x := fun x ↦ by
    have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (1 / 10 : ℝ) ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const ((1 / 10 : ℝ) ^ 2)
    have hsqrt : HasDerivAt f ((2 * x) / (2 * Real.sqrt (x ^ 2 + (1 / 10 : ℝ) ^ 2))) x :=
      hbase.sqrt (hpos_inner x).ne'
    have hg_eq : (2 * x) / (2 * Real.sqrt (x ^ 2 + (1 / 10 : ℝ) ^ 2)) = g x := by
      dsimp [g]; ring
    rw [hg_eq] at hsqrt
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (g x) = innerSL ℝ (g x) := by
      ext
      simp [innerSL_apply_apply, RCLike.inner_apply]
    simpa [hclm] using hsqrt.hasFDerivAt
  have hlip : ∀ x y : ℝ, |f x - f y| ≤ 1 * |x - y| := fun x y ↦ by
    have hderiv_bound : ∀ t : ℝ, ‖innerSL ℝ (g t)‖ ≤ (1 : ℝ) := fun t ↦ by
      rw [innerSL_apply_norm, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (hpos_inner t)),
        div_le_one (Real.sqrt_pos.mpr (hpos_inner t))]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (1 / 10 : ℝ)])
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t _ ↦ (hdiff t).hasFDerivWithinAt) (fun t _ ↦ hderiv_bound t) convex_univ
      (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs, abs_sub_comm] using hmv
  have hnot_smooth : ¬ TauCeti.HasLipschitzGrad 1 f g := by
    intro hs
    have h0 := hs.lipschitz (1 / 10 : ℝ) 0
    simp only [sub_zero, Real.norm_eq_abs, g] at h0
    have hval0 : (0 : ℝ) / Real.sqrt ((0 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2) = 0 := zero_div _
    rw [hval0, sub_zero] at h0
    have hsqrt_pos : 0 < Real.sqrt ((1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2) := by positivity
    have hsimp : (1 / 10 : ℝ) / Real.sqrt ((1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2) =
        1 / Real.sqrt 2 := by
      have hid : (1 / 10 : ℝ) ^ 2 + (1 / 10 : ℝ) ^ 2 = (1 / 10 : ℝ) ^ 2 * 2 := by ring
      rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]
      field_simp
    rw [hsimp, abs_of_pos (by positivity), abs_of_pos (by norm_num), one_mul] at h0
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have : 1 / (2 : ℝ) < 1 / Real.sqrt 2 := one_div_lt_one_div_of_lt (by positivity) hsqrt2_lt
    linarith
  have hquad : f 0 + inner ℝ (g 0) ((1 / 10 : ℝ) - 0) +
      (1 / 2 : ℝ) * ‖(1 / 10 : ℝ) - 0‖ ^ 2 < f (1 / 10) := by
    have hf0 : f 0 = 1 / 10 := by
      dsimp [f]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    rw [hf0, hg0, inner_zero_left, sub_zero, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hlhs : (1 / 10 : ℝ) + 0 + 1 / 2 * (1 / 10) ^ 2 = 21 / 200 := by norm_num
    rw [hlhs]
    dsimp [f]
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨hdiff, hlip, hnot_smooth, hquad⟩

/-- **ERRATA Item 6(a) (Appendix B Eq. (844) multi-BS simplex weight dropping)**:
For two base stations with simplex weights `w = (1/2, 1/2)` and gradients `g₀ = g₁ = 1`,
`∑ m, w m * ‖g m‖₁ = 1 < 2 = ∑ m, ‖g m‖₁`, reversing the lower-side bound needed in Eq. (844).
-/
theorem erratum_eq844_simplex_weight_drop_false :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    IsSimplexWeights Finset.univ w ∧
    ∑ m : Fin 2, w m * vecL1Norm (g m) < ∑ m : Fin 2, vecL1Norm (g m) := by
  refine ⟨⟨fun _ _ ↦ by norm_num, by simp⟩, ?_⟩
  simp [vecL1Norm_def]

/-- **ERRATA Item 6(b) (Appendix B Eq. (819) multi-BS quadratic and heterogeneous cross-terms)**:
With `B = 2` and simplex weights `w = (1/2, 1/2)`:
1. Dropping quadratic cross-terms in Eq. (819) fails:
   `∑ m, (w m * Real.sign 1)^2 = 1/2 < 1 = (∑ m, w m * Real.sign 1)^2`.
2. Replacing the shared objective gradient `gφ = ∇_φ J` by distinct per-BS functions
   `g₀ = 1, g₁ = -1` even at zero noise (`gtilde = g`) breaks Eq. (819):
   `-(∑ m, w m * ‖g m‖₁) = -1 < 0 = (∑ m, w m * g m) · -(∑ m', w m' * Real.sign (g m'))`.
-/
theorem erratum_eq819_heterogeneous_cross_terms_false :
    let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then 1 else -1
    IsSimplexWeights Finset.univ w ∧
    (∑ m : Fin 2, (w m * Real.sign (g 0 0)) ^ 2 <
      (∑ m : Fin 2, w m * Real.sign (g 0 0)) ^ 2) ∧
    (-(∑ m : Fin 2, w m * vecL1Norm (g m)) <
      ∑ i : Fin 1, (∑ m : Fin 2, w m * g m i) *
        -(∑ m' : Fin 2, w m' * Real.sign (g m' i))) := by
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let g : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then 1 else -1
  have hw : IsSimplexWeights Finset.univ w := ⟨fun _ _ ↦ by norm_num, by simp [w]⟩
  have hquad : ∑ m : Fin 2, (w m * Real.sign (g 0 0)) ^ 2 <
      (∑ m : Fin 2, w m * Real.sign (g 0 0)) ^ 2 := by
    have hs : Real.sign (g 0 0) = 1 := by simp [g]
    simp [w, hs]
    norm_num
  have hlin : -(∑ m : Fin 2, w m * vecL1Norm (g m)) <
      ∑ i : Fin 1, (∑ m : Fin 2, w m * g m i) *
        -(∑ m' : Fin 2, w m' * Real.sign (g m' i)) := by
    have hg0 : g 0 0 = 1 := rfl
    have hg1 : g 1 0 = -1 := rfl
    have hs1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Fin.sum_univ_two, vecL1Norm_def, w, hg0, hg1, Real.sign_one, hs1]
    norm_num
  exact ⟨hw, hquad, hlin⟩

/-- **ERRATA Item 7(a) (Algorithm 1 Eq. (345) / Eq. (380) `φ`-projection vs. step descent)**:
At `φ₀ = (1, 0) ∈ Optimization.stdSimplex (Fin 2)` with `0`-smooth objective `J(φ) = -φ 0`
(`gφ = (-1, 0)`, `‖gφ‖₁ = 1`), projecting the signSGD step back onto `stdSimplex (Fin 2)` permits
no descent (`0 ≤ J x - J φ₀` for every `x ∈ stdSimplex (Fin 2)`), strictly violating the `-η ‖gφ‖₁`
one-step descent inequality used in Appendix B Eq. (844) and Theorem 2. -/
theorem erratum_alg1_phi_projection_breaks_descent_false :
    let K := Optimization.stdSimplex (Fin 2)
    let φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun φ ↦ -(φ 0)
    let gφ : Fin 2 → ℝ := ![-1, 0]
    φ₀ ∈ K ∧
    (∀ φ₁ φ₂ : EuclideanSpace ℝ (Fin 2),
      |J φ₂ - (J φ₁ + ∑ i : Fin 2, gφ i * (φ₂ i - φ₁ i))| ≤
        ∑ i : Fin 2, ((0 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2) ∧
    vecL1Norm gφ = 1 ∧
    ∀ x ∈ K, -(1 : ℝ) * vecL1Norm gφ < J x - J φ₀ := by
  let K := Optimization.stdSimplex (Fin 2)
  let φ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun φ ↦ -(φ 0)
  let gφ : Fin 2 → ℝ := ![-1, 0]
  have hφ0 : φ₀ ∈ K := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [φ₀]
    · simp [φ₀, Fin.sum_univ_two]
  have hsmooth : ∀ φ₁ φ₂ : EuclideanSpace ℝ (Fin 2),
      |J φ₂ - (J φ₁ + ∑ i : Fin 2, gφ i * (φ₂ i - φ₁ i))| ≤
        ∑ i : Fin 2, ((0 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2 := fun φ₁ φ₂ ↦ by
    have h0 : J φ₂ - (J φ₁ + ∑ i : Fin 2, gφ i * (φ₂ i - φ₁ i)) = 0 := by
      simp [J, gφ, Fin.sum_univ_two]
      ring
    rw [h0, abs_zero]
    simp
  have hnorm : vecL1Norm gφ = 1 := by
    simp [vecL1Norm_def, gφ, Fin.sum_univ_two]
  have hstall : ∀ x ∈ K, -(1 : ℝ) * vecL1Norm gφ < J x - J φ₀ := by
    intro x hx
    rw [Optimization.mem_stdSimplex_iff] at hx
    have hx1 : 0 ≤ x 1 := hx.1 1
    have hxsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
    have hle1 : x 0 ≤ 1 := by linarith
    have hdiff : 0 ≤ J x - J φ₀ := by
      simp only [J, φ₀, Matrix.cons_val_zero]
      linarith
    rw [hnorm]
    linarith
  exact ⟨hφ0, hsmooth, hnorm, hstall⟩

/-- **ERRATA Item 7(b) (Algorithm 1 `argmin_{x ∈ Δ} ‖x - v‖₁` vs. Definition 5 `convexProj`)**:
At `x = (1, 0) ∈ Optimization.stdSimplex (Fin 2)` with `g = (1, 0)` and `v = x - g = (0, 0)`,
the `ℓ₁`-simplex projection is non-unique (`yA = (0, 1)` and `yB = (1/2, 1/2)` both minimize
`vecL1Norm (· - v)` at value `1`), `yB = Optimization.convexProj K v ≠ yA`, and picking `yA`
violates Lemma 2 (`inner ℝ g (x - yA) = 1 < 2 = ‖x - yA‖ ^ 2`). -/
theorem erratum_alg1_l1_vs_l2_projection_mismatch :
    let K := Optimization.stdSimplex (Fin 2)
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : EuclideanSpace ℝ (Fin 2) := x - (1 : ℝ) • g
    let yA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let yB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    x ∈ K ∧ yA ∈ K ∧ yB ∈ K ∧ yA ≠ yB ∧
    (∀ z ∈ K, vecL1Norm (fun i ↦ yA i - v i) ≤
      vecL1Norm (fun i ↦ z i - v i)) ∧
    (∀ z ∈ K, vecL1Norm (fun i ↦ yB i - v i) ≤
      vecL1Norm (fun i ↦ z i - v i)) ∧
    Optimization.convexProj K v = yB ∧
    inner ℝ g (x - yA) < ‖x - yA‖ ^ 2 := by
  let K := Optimization.stdSimplex (Fin 2)
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := x - (1 : ℝ) • g
  let yA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let yB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx : x ∈ K := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [x]
    · simp [x, Fin.sum_univ_two]
  have hyA : yA ∈ K := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [yA]
    · simp [yA, Fin.sum_univ_two]
  have hyB : yB ∈ K := by
    rw [Optimization.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [yB]
    · simp [yB, Fin.sum_univ_two]; norm_num
  have hne : yA ≠ yB := by
    intro h
    have h0 : yA 0 = yB 0 := congrArg (fun z ↦ z 0) h
    norm_num [yA, yB] at h0
  have hv0 : v = 0 := by
    ext i
    fin_cases i <;> simp [v, x, g]
  have hl1 : ∀ z ∈ K, vecL1Norm (fun i ↦ z i - v i) = 1 := fun z hz ↦ by
    rw [Optimization.mem_stdSimplex_iff] at hz
    rw [hv0]
    simp only [vecL1Norm_def, PiLp.zero_apply, sub_zero, Fin.sum_univ_two,
      abs_of_nonneg (hz.1 0), abs_of_nonneg (hz.1 1)]
    simpa [Fin.sum_univ_two] using hz.2
  have hproj : Optimization.convexProj K v = yB := by
    symm
    rw [Optimization.eq_convexProj_iff_inner_le_zero Optimization.stdSimplex_nonempty
      Optimization.isClosed_stdSimplex Optimization.convex_stdSimplex]
    refine ⟨hyB, fun z hz ↦ ?_⟩
    rw [Optimization.mem_stdSimplex_iff] at hz
    have hzsum : z 0 + z 1 = 1 := by simpa [Fin.sum_univ_two] using hz.2
    rw [hv0, zero_sub, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, PiLp.neg_apply, RCLike.inner_apply, conj_trivial,
      PiLp.sub_apply]
    have hyB0 : yB 0 = 1 / 2 := rfl
    have hyB1 : yB 1 = 1 / 2 := rfl
    rw [hyB0, hyB1]
    linarith
  have hlem2_fail : inner ℝ g (x - yA) < ‖x - yA‖ ^ 2 := by
    have hin : inner ℝ g (x - yA) = 1 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, x, yA, g]
    have hnsq : ‖x - yA‖ ^ 2 = 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two, x, yA]
      norm_num
    linarith
  exact ⟨hx, hyA, hyB, hne,
    fun z hz ↦ by rw [hl1 yA hyA, hl1 z hz],
    fun z hz ↦ by rw [hl1 yB hyB, hl1 z hz],
    hproj, hlem2_fail⟩

/-- **ERRATA Item 7(c) (Theorem 2 Eqs. (434)–(436), `T ≥ (δ/2)^2` nonnegativity threshold)**:
When `delta = 4` and `T = 1` (`T < (delta / 2)^2`), the stationarity coefficient `1 - δ / (2√T)` is
`-1 < 0`, making `dpflStationarityTerm` negative on nonzero projected gradients. -/
theorem erratum_thm2_negative_stationarity_coeff_false :
    dpflStationarityTerm 1 4 0 0 0 1 0 0 < 0 := by
  simp [dpflStationarityTerm_def]
  norm_num

/-- **ERRATA Item 7(d) (Theorem 2 Eq. (430) / Theorem 3 Eq. (514), `Q* - Q₀` sign reversal)**:
Under gradient descent on a `1`-smooth nonnegative objective `J(φ) = (φ 0)^2 / 2` (`JStar = 0`,
`φ₀ = 1`, `B = 1`, `T = 1`, zero noise `ω = 0`), replacing `J₀ - J* = 1/2` by literal
`J* - J₀ = -1/2` yields RHS `0 < 1 = dpflIterStationarity ... 0`. -/
theorem erratum_thm2_qstar_minus_q0_sign_false :
    let K : Set ℝ := {0}
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let J : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → ℝ := fun φ _ _ _ ↦ (φ 0) ^ 2 / 2
    let gφ : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → (Fin 1 → ℝ) := fun φ _ _ _ _ ↦ φ 0
    let gtilde : ℕ → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let φ₀ : Fin 1 → ℝ := fun _ ↦ 1
    let traj := dpflTrajectory K K K w (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
      (fun _ _ _ _ ↦ 0) (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1)
      (1 / Real.sqrt 1) gtilde φ₀ 0 0 0
    (∀ φ σ ρ υ, (0 : ℝ) ≤ J φ σ ρ υ) ∧
    (∀ φ₁ φ₂ σ ρ υ,
      |J φ₂ σ ρ υ - (J φ₁ σ ρ υ + ∑ i : Fin 1, gφ φ₁ σ ρ υ i * (φ₂ i - φ₁ i))| ≤
        ∑ i : Fin 1, ((1 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2) ∧
    (1 / Real.sqrt 1) * (2 * (0 : ℝ) + (1 : ℝ) / 2 + (0 - J φ₀ 0 0 0)) <
      (1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1,
        dpflIterStationarity K K K w gφ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
          (fun _ _ _ _ ↦ 0) 1 0 0 0 traj t := by
  let K : Set ℝ := {0}
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let J : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → ℝ := fun φ _ _ _ ↦ (φ 0) ^ 2 / 2
  let gφ : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → (Fin 1 → ℝ) := fun φ _ _ _ _ ↦ φ 0
  let gtilde : ℕ → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let φ₀ : Fin 1 → ℝ := fun _ ↦ 1
  let traj := dpflTrajectory K K K w (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
    (fun _ _ _ _ ↦ 0) (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1)
    (1 / Real.sqrt 1) gtilde φ₀ 0 0 0
  refine ⟨fun φ _ _ _ ↦ by dsimp [J]; positivity, fun φ₁ φ₂ _ _ _ ↦ ?_, ?_⟩
  · have hid : J φ₂ 0 0 0 - (J φ₁ 0 0 0 + ∑ i : Fin 1, gφ φ₁ 0 0 0 i * (φ₂ i - φ₁ i)) =
        ∑ i : Fin 1, ((1 : ℝ) / 2) * (φ₂ i - φ₁ i) ^ 2 := by
      simp [J, gφ]; ring
    change |J φ₂ 0 0 0 - (J φ₁ 0 0 0 + ∑ i : Fin 1, gφ φ₁ 0 0 0 i * (φ₂ i - φ₁ i))| ≤ _
    rw [hid, abs_of_nonneg]
    simp [sq_nonneg]
  · have hproj0 : Optimization.convexProj K (0 : ℝ) = 0 :=
      Optimization.convexProj_mem ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0) (0 : ℝ)
    have hlhs : (1 / Real.sqrt 1) * (2 * (0 : ℝ) + (1 : ℝ) / 2 + (0 - J φ₀ 0 0 0)) = 0 := by
      dsimp [J, φ₀]; norm_num
    have hrhs : (1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1,
        dpflIterStationarity K K K w gφ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
          (fun _ _ _ _ ↦ 0) 1 0 0 0 traj t = 1 := by
      simp [traj, dpflIterStationarity_def, dpflStationarityTerm_def, projectedGradient_def,
        vecL1Norm_def, gφ, φ₀, w, hproj0]
    rw [hlhs, hrhs]
    norm_num

/-- **ERRATA Item 8(a) (Appendix C Eqs. (937)–(938), reversed inequality)**:
For every `x > 0`, `1 - x < exp(-x)` strictly, refuting the paper's `exp(-x) ≤ 1 - x` step. -/
theorem erratum_thm3_exp_ineq_reversed {x : ℝ} (hx : 0 < x) :
    1 - x < Real.exp (-x) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  linarith

/-- **ERRATA Item 8(b) (Theorem 3 literal Eq. (513) with nonzero quadratic `J`)**:
Under all hypotheses of `thm_guarant_delay` (`T = 1, C = 1, λ = 2, Dmax = 1, B = 1`,
`J(φ) = (φ_0 - 1)^2/2`, `Kσ = Kρ = Kυ = {0}`), the true expectation equals `1` while the literal
Eq. (513) RHS equals `0`. -/
theorem erratum_thm3_literal_eq513_false :
    let P : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
    let ℱ := MeasureTheory.fairCoinFiltration
    let K : Set ℝ := {0}
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let J : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → ℝ := fun φ _ _ _ ↦ (φ 0 - 1) ^ 2 / 2
    let gφ : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → (Fin 1 → ℝ) := fun φ _ _ _ _ ↦ φ 0 - 1
    let gtilde : ℕ → Bool → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ -1
    let Y := MeasureTheory.fairCoinWalk
    Supermartingale Y ℱ P ∧
    (∀ k < 1, ∀ ω, |Y (k + 1) ω - Y k ω| ≤ (1 : ℝ)) ∧
    (1 : ℝ) * (1 - (2 : ℝ) ^ 2 / (2 * (1 : ℝ) * (1 : ℝ) ^ 2)) +
        (1 / Real.sqrt 1) * (2 * (0 : ℝ) + (1 : ℝ) / 2 + (J (fun _ ↦ 0) 0 0 0 - 0)) <
      ∫ ω, ((1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1,
        dpflIterStationarity K K K w gφ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
          (fun _ _ _ _ ↦ 0) 1 0 0 0
          (dpflTrajectory K K K w (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
            (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1)
            (fun k ↦ gtilde k ω) (fun _ ↦ 0) 0 0 0) t) ∂P := by
  let P : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let ℱ := MeasureTheory.fairCoinFiltration
  let K : Set ℝ := {0}
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let J : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → ℝ := fun φ _ _ _ ↦ (φ 0 - 1) ^ 2 / 2
  let gφ : (Fin 1 → ℝ) → ℝ → ℝ → ℝ → (Fin 1 → ℝ) := fun φ _ _ _ _ ↦ φ 0 - 1
  let gtilde : ℕ → Bool → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ -1
  let Y := MeasureTheory.fairCoinWalk
  have hsup : Supermartingale Y ℱ P := MeasureTheory.martingale_fairCoinWalk.supermartingale
  refine ⟨hsup, fun k hk ω ↦ ?_, ?_⟩
  · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    cases ω <;> simp [MeasureTheory.fairCoinWalk_apply]
  · have hrhs : (1 : ℝ) * (1 - (2 : ℝ) ^ 2 / (2 * (1 : ℝ) * (1 : ℝ) ^ 2)) +
        (1 / Real.sqrt 1) * (2 * (0 : ℝ) + (1 : ℝ) / 2 + (J (fun _ ↦ 0) 0 0 0 - 0)) = 0 := by
      dsimp [J]; norm_num
    have hproj0 : Optimization.convexProj K (0 : ℝ) = 0 :=
      Optimization.convexProj_mem ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0) (0 : ℝ)
    have hintegrand : ∀ _ω : Bool,
        ((1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1,
          dpflIterStationarity K K K w gφ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
            (fun _ _ _ _ ↦ 0) 1 0 0 0
            (dpflTrajectory K K K w (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
              (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1)
              (fun k ↦ gtilde k _ω) (fun _ ↦ 0) 0 0 0) t) = 1 := fun _ω ↦ by
      simp [dpflIterStationarity_def, dpflStationarityTerm_def, projectedGradient_def,
        vecL1Norm_def, gφ, w, hproj0]
    rw [hrhs]
    have hfn : (fun ω : Bool ↦ (1 / (1 : ℝ)) * ∑ t ∈ Finset.range 1,
        dpflIterStationarity K K K w gφ (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
          (fun _ _ _ _ ↦ 0) 1 0 0 0
          (dpflTrajectory K K K w (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0) (fun _ _ _ _ ↦ 0)
            (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1) (1 / Real.sqrt 1)
            (fun k ↦ gtilde k ω) (fun _ ↦ 0) 0 0 0) t) = fun _ ↦ (1 : ℝ) :=
      funext hintegrand
    rw [hfn, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num

/-- **ERRATA Item 8(c) (Theorem 3 literal Eq. (513) with strictly positive outage probability)**:
Even when `Y` is a genuine bounded-difference martingale (`Y 0 = 0`, `|Y(k+1) - Y k| ≤ 1`) whose
outage event `{ω | λ ≤ Y T ω}` has strictly positive probability (`1 / 16` for a 4-step fair
random walk on `Fin 4 → Bool`, `T = 4`, `C = 1`, `λ = 3`, `Dmax = 1`), the literal Eq. (513)
delay term `(1 / 4) * (1 - 3^2 / 8) = -1 / 32 < 0 = LHS`. -/
theorem erratum_thm3_literal_eq513_nonempty_outage_false :
    let P : Measure (Fin 4 → Bool) := uniformCoinVecMeasure 4
    let ℱ := coinVectorFiltration 4
    let Y : ℕ → (Fin 4 → Bool) → ℝ := fun n ω ↦
      ∑ k ∈ Finset.range (min n 4), (if hk : k < 4 then (if ω ⟨k, hk⟩ then (1 : ℝ) else -1) else 0)
    Supermartingale Y ℱ P ∧
    Y 0 = 0 ∧
    0 < P.real {ω | (3 : ℝ) ≤ Y 4 ω} ∧
    (∀ k < 4, ∀ ω, |Y (k + 1) ω - Y k ω| ≤ (1 : ℝ)) ∧
    ((1 : ℝ) / 4) * (1 - (3 : ℝ) ^ 2 / (2 * (4 : ℝ) * (1 : ℝ) ^ 2)) + 0 < 0 := by
  let P : Measure (Fin 4 → Bool) := uniformCoinVecMeasure 4
  let ℱ := coinVectorFiltration 4
  let Y : ℕ → (Fin 4 → Bool) → ℝ := fun n ω ↦
    ∑ k ∈ Finset.range (min n 4), (if hk : k < 4 then (if ω ⟨k, hk⟩ then (1 : ℝ) else -1) else 0)
  have hadp : StronglyAdapted ℱ Y := fun n ↦ by
    let fn : (Fin 4 → Bool) → ℝ := fun v ↦
      ∑ k ∈ Finset.range (min n 4),
        (if hk : k < 4 then (if v ⟨k, hk⟩ then (1 : ℝ) else -1) else 0)
    have heq : Y n = fn ∘ prefixVec 4 n := by
      ext ω
      simp only [Function.comp_apply, Y, fn]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := (Finset.mem_range.mp hk).trans_le (min_le_left n 4)
      by_cases hk4 : k < 4
      · simp [hk4, prefixVec_def, hkn]
      · simp [hk4]
    rw [heq]
    refine ((measurable_of_finite fn).comp ?_).stronglyMeasurable
    change Measurable[MeasurableSpace.comap (prefixVec 4 n) inferInstance] (prefixVec 4 n)
    exact measurable_iff_comap_le.mpr le_rfl
  have hsup : Supermartingale Y ℱ P := by
    refine supermartingale_of_condExp_sub_nonneg_nat hadp (fun _ ↦ Integrable.of_finite) fun k ↦ ?_
    by_cases hk4 : k < 4
    · have hmin1 : min (k + 1) 4 = k + 1 := Nat.min_eq_left (by omega)
      have hmin0 : min k 4 = k := Nat.min_eq_left (by omega)
      let fInd : (Fin 4 → Bool) → ℝ := fun ω ↦ if ω ⟨k, hk4⟩ then (1 : ℝ) else 0
      have hdiff : Y k - Y (k + 1) = (fun _ : Fin 4 → Bool ↦ (1 : ℝ)) - (2 : ℝ) • fInd := by
        ext ω
        have hk_eq : Y k ω - Y (k + 1) ω = -(if ω ⟨k, hk4⟩ then (1 : ℝ) else -1) := by
          dsimp [Y]
          rw [hmin1, hmin0, Finset.sum_range_succ]
          simp [hk4]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hk_eq, fInd]
        cases ω ⟨k, hk4⟩ <;> norm_num
      have hf_int : Integrable fInd P := Integrable.of_finite
      have hsub := condExp_sub (integrable_const (1 : ℝ)) (hf_int.smul (2 : ℝ)) (ℱ k)
      have hsm : P[(2 : ℝ) • fInd | ℱ k] =ᵐ[P] (2 : ℝ) • P[fInd | ℱ k] :=
        condExp_smul (2 : ℝ) fInd (ℱ k)
      have hcoord := uniformCoinVec_condExp_coord (⟨k, hk4⟩ : Fin 4)
      have hc1 : P[fun _ : Fin 4 → Bool ↦ (1 : ℝ) | ℱ k] = fun _ ↦ (1 : ℝ) :=
        condExp_const (ℱ.le k) 1
      rw [hdiff]
      filter_upwards [hsub, hsm, hcoord] with ω hs hm hco
      rw [hs, hc1, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul]
      have hco' : P[fInd | ℱ k] ω = 1 / 2 := hco
      rw [hco']
      norm_num
    · have hmin1 : min (k + 1) 4 = 4 := Nat.min_eq_right (by omega)
      have hmin0 : min k 4 = 4 := Nat.min_eq_right (by omega)
      have h0 : Y k - Y (k + 1) = 0 := by
        ext ω; simp [Y, hmin1, hmin0]
      rw [h0, condExp_zero]
  have hY0 : Y 0 = 0 := by ext ω; simp [Y]
  refine ⟨hsup, hY0, ?_, ?_, by norm_num⟩
  · have hsub : ({(fun _ : Fin 4 ↦ true)} : Set (Fin 4 → Bool)) ⊆
        {ω : Fin 4 → Bool | (3 : ℝ) ≤ Y 4 ω} := by
      intro ω hω
      rw [Set.mem_singleton_iff] at hω
      subst hω
      rw [Set.mem_ofPred_eq]
      dsimp [Y]
      rw [min_self, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      norm_num
    have hpos_sing : (0 : ℝ) < P.real ({(fun _ : Fin 4 ↦ true)} : Set (Fin 4 → Bool)) := by
      dsimp [P]
      rw [uniformCoinVecMeasure_def, Measure.real, smul_apply, smul_eq_mul,
        Measure.count_singleton, mul_one, ENNReal.toReal_inv]
      norm_num
    exact hpos_sing.trans_le (measureReal_mono hsub)
  · intro k hk ω
    have hmin1 : min (k + 1) 4 = k + 1 := Nat.min_eq_left (by omega)
    have hmin0 : min k 4 = k := Nat.min_eq_left (by omega)
    dsimp [Y]
    rw [hmin1, hmin0, Finset.sum_range_succ, add_sub_cancel_left]
    simp only [hk, ↓reduceDIte]
    cases ω ⟨k, hk⟩ <;> norm_num

end ErrataCounterexamplesPart2

end Papers.arxiv_2501_11745
