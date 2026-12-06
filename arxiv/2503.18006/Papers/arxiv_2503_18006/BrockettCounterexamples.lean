module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Victoria Grushkovskaya,
   "On classical solutions in the stabilization problem for nonholonomic control systems with
   time-varying feedback laws", arXiv:2503.18006 (v1), https://arxiv.org/abs/2503.18006, DOI:
   https://doi.org/10.1109/CDC57313.2025.11312233. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18006.BrockettIntegrator
public import Papers.arxiv_2503_18006.PicardLindelof
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases

/-!
# Local Classical Solutions and Formal Refutation of `hrem` for `brockettLyapunov 3`

Specializes Picard–Lindelöf local existence to the 10-state Brockett closed-loop system `(3.4)` at
`p = 3` and proves **Erratum 4**: Theorem 1's remainder dominance condition `iii)`
(`|r(x⁰, ε, γ)| ≤ -c_r W(x⁰)`) is **false** on every neighborhood `D'` of the origin for the
quadratic-planar Lyapunov candidate `brockettLyapunov 3` (`V(x) = (1/2) ∑_{j<4} x_j² +
(1/6) ∑_{j≥4} x_j⁶`), because along `x⁰ = z e_4` (`z → 0⁺`) the `[g_0, g_1^{(0,1)}]`
drift–oscillation cross-term excites `|x_1(ε)| = Θ_{ε,γ}(z^{5/2})`, making
`V(x(ε)) - V(x⁰) ≥ c(ε, γ) z⁵ > 0` whereas `-W(x⁰) = γ² z¹⁰`.
-/

@[expose] public section

noncomputable section

open Set Real Filter VectorField
open scoped Topology

namespace Papers.arxiv_2503_18006

/-! ### 0. Erratum 3 Counterexample: Non-Global Negative Definiteness of `W(x)` at `p = 3` -/

/-- Exact evaluation of `W(x)` at `p = 3` on the 2-plane `x = K e_0 + M e_4`:
`W(K e_0 + M e_4) = K² ((5/4) γ² M⁴ - 1) - γ² M¹⁰`. -/
theorem brockett_lyapunovMainPart_p3_e0_e4 (γ K M : ℝ) :
    let x : EuclideanSpace ℝ (Fin 10) := vecOf ![K, 0, 0, 0, M, 0, 0, 0, 0, 0]
    lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ x =
      K ^ 2 * ((5 / 4) * γ ^ 2 * M ^ 4 - 1) - γ ^ 2 * M ^ 10 := by
  intro x
  have hLg0 : lieDeriv brockettG0 (brockettLyapunov 3) x = -K ^ 2 := by
    rw [lieDeriv_def, fderiv_brockettLyapunov_p3, brockettG0_eq]
    simp [x, vecOf_apply]
    ring
  have hsum : ∑ I ∈ brockettPairs,
      lieDeriv (VectorField.lieBracket ℝ (brockettGI 3 I I.1) (brockettGI 3 I I.2))
        (brockettLyapunov 3) x =
      (5 / 4) * K ^ 2 * M ^ 4 - M ^ 10 := by
    dsimp only [brockettPairs_def]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [brockett_pair_bracket_p3 (by decide) x, brockett_pair_bracket_p3 (by decide) x,
      brockett_pair_bracket_p3 (by decide) x, brockett_pair_bracket_p3 (by decide) x,
      brockett_pair_bracket_p3 (by decide) x, brockett_pair_bracket_p3 (by decide) x]
    simp [brockettTargetIdx_def, fderiv_brockettLyapunov_p3, brockettFields_def, x, vecOf_apply]
    ring
  rw [lyapunovMainPart_def, hLg0, hsum]
  ring

/-- **Erratum 3 counterexample (`arXiv:2503.18006v1`, `classical-preprint.tex:587`)**:
Contrary to the claim in Section 3 that condition `ii)` of Theorem 1 (`W` negative definite on
`D = ℝ¹⁰`) holds globally on `ℝ¹⁰` for `p ≥ 5 / 4`, at `p = 3` there is **no** gain `γ ∈ ℝ` for
which `lyapunovMainPart` is negative definite on `ℝ¹⁰`: for `γ = 0`, `W(e_4) = 0`, and for
`γ ≠ 0`, taking `M = |γ|⁻¹ + 2` and `K = |γ| M⁵ + 1` gives `W(K e_0 + M e_4) > 0`. -/
theorem brockett_erratum_p3_not_global_negDef (γ : ℝ) :
    ¬ IsNegativeDefiniteOn
        (lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ)
        univ := by
  rintro ⟨_, hneg⟩
  by_cases hγ : γ = 0
  · subst hγ
    let x : EuclideanSpace ℝ (Fin 10) := vecOf ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
    have hx_ne : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun (congrArg WithLp.ofLp h0) 4
    have hlt := hneg x (mem_univ x) hx_ne
    have hval := brockett_lyapunovMainPart_p3_e0_e4 0 0 1
    dsimp only at hval; rw [hval] at hlt; norm_num at hlt
  · have hγ_abs_pos : 0 < |γ| := abs_pos.mpr hγ
    let M : ℝ := |γ|⁻¹ + 2
    let K : ℝ := |γ| * M ^ 5 + 1
    let x : EuclideanSpace ℝ (Fin 10) := vecOf ![K, 0, 0, 0, M, 0, 0, 0, 0, 0]
    have hM_gt2 : 2 < M := by dsimp only [M]; linarith [inv_pos.mpr hγ_abs_pos]
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have : K = 0 := by simpa [x] using congrFun (congrArg WithLp.ofLp h0) 0
      linarith
    have hlt := hneg x (mem_univ x) hx_ne
    have hval := brockett_lyapunovMainPart_p3_e0_e4 γ K M
    dsimp only at hval; rw [hval] at hlt
    have hγM : 1 < |γ| * M := by
      dsimp only [M]; rw [mul_add, mul_inv_cancel₀ hγ_abs_pos.ne']; linarith
    have hγ2M4 : 4 < γ ^ 2 * M ^ 4 := by
      calc 4 = 1 * 4 := by norm_num
        _ < (|γ| * M) ^ 2 * M ^ 2 := mul_lt_mul'' (by nlinarith) (by nlinarith) zero_le_one
            (by norm_num)
        _ = γ ^ 2 * M ^ 4 := by rw [mul_pow, sq_abs]; ring
    have hK2 : K ^ 2 = γ ^ 2 * M ^ 10 + 2 * |γ| * M ^ 5 + 1 := by
      dsimp only [K]
      calc (|γ| * M ^ 5 + 1) ^ 2 = |γ| ^ 2 * M ^ 10 + 2 * |γ| * M ^ 5 + 1 := by ring
        _ = γ ^ 2 * M ^ 10 + 2 * |γ| * M ^ 5 + 1 := by rw [sq_abs]
    have hM5_pos : 0 < M ^ 5 := by positivity
    nlinarith

/-! ### 1. Local Picard–Lindelöf Classical Solutions for the 10D Brockett System (`p = 3`) -/

/-- **Local classical solution existence for the 10-state Brockett closed-loop ODE at `p = 3`.**
For every `R > 0`, `γ ∈ ℝ`, `ε > 0`, and `0 ≤ τ ≤ ε`, there exist `δ > 0` (`δ ≤ R`) and
`C_gron ≥ 1` such that every `x⁰ ∈ Metric.ball 0 δ` admits a classical solution `x` in
`Metric.ball 0 R` on `[0, τ]` with `x 0 = x⁰` and `‖x t‖ ≤ C_gron ‖x⁰‖`. -/
theorem brockett_p3_exists_local_classicalSolution {R : ℝ} (hR : 0 < R)
    (γ : ℝ) {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ∈ Icc 0 ε) :
    ∃ δ > 0, δ ≤ R ∧ ∃ C_gron ≥ 1,
      ∀ x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ,
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 10),
          x 0 = x0 ∧
          IsClassicalSolutionOn
            (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
            (Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) R) (Icc 0 τ) x ∧
          ∀ t ∈ Icc 0 τ, ‖x t‖ ≤ C_gron * ‖x0‖ :=
  exists_local_classicalSolution_closedLoop isOpen_univ (by decide)
    (brockettG0_contDiff.of_le le_top).contDiffOn
    (fun _ hI k ↦ ((brockettGI_p3_contDiff hI k).of_le one_le_two).contDiffOn)
    brockettG0_zero (fun I _ k ↦ brockettGI_p3_zero I k)
    hR (subset_univ _) γ hε hτ

/-! ### 2. Modular Coordinate Estimates and Variation of Constants on `x_1(t)` -/

private lemma abs_brockettVI_p3_le_norm (I : Fin 4 × Fin 4) (k : Fin 4)
    (y : EuclideanSpace ℝ (Fin 10)) :
    |brockettVI 3 I k y| ≤ ‖y‖ ^ (5 / 2 : ℝ) := by
  have h1_le : 1 / Real.sqrt 2 ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt one_le_two
  have hsign_le : ∀ u : ℝ, |Real.sign u| ≤ 1 := fun u ↦ by
    rcases lt_trichotomy u 0 with h | rfl | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, *]
  by_cases hI : I ∈ brockettPairs
  · have hcoord : |y (brockettTargetIdx I)| ^ (5 / 2 : ℝ) ≤ ‖y‖ ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) (PiLp.norm_apply_le y _) (by norm_num)
    by_cases hk1 : k = I.1
    · subst hk1
      rw [brockettVI_p3_fst hI]; dsimp only
      rw [abs_mul, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact (mul_le_mul h1_le hcoord (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq
        (one_mul _)
    · by_cases hk2 : k = I.2
      · subst hk2
        rw [brockettVI_p3_snd hI]; dsimp only
        rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)),
          abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hsc : |Real.sign (y (brockettTargetIdx I))| * |y (brockettTargetIdx I)| ^ (5 / 2 : ℝ) ≤
            ‖y‖ ^ (5 / 2 : ℝ) :=
          (mul_le_mul (hsign_le _) hcoord (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).trans_eq
            (one_mul _)
        exact (mul_le_mul h1_le hsc (by positivity) zero_le_one).trans_eq (one_mul _)
      · simp [brockettVI_def, hI, hk1, hk2, Real.rpow_nonneg (norm_nonneg y)]
  · simp [brockettVI_def, hI, Real.rpow_nonneg (norm_nonneg y)]

private lemma abs_brockettFields_bracket_coord_le_norm (k : Fin 4) {r : Fin 10} (hr : 4 ≤ r.1)
    (y : EuclideanSpace ℝ (Fin 10)) :
    |brockettFields k y r| ≤ ‖y‖ := by
  have hp : ∀ j : Fin 10, |y j| ≤ ‖y‖ := PiLp.norm_apply_le y
  fin_cases k <;> fin_cases r <;> simp_all [brockettFields_def, vecOf_apply]

private lemma sign_abs_rpow_five_halves_lip {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |Real.sign a * |a| ^ (5 / 2 : ℝ) - Real.sign b * |b| ^ (5 / 2 : ℝ)| ≤ (5 / 2) * |a - b| := by
  have ha_mem : a ∈ Icc (-1 : ℝ) 1 := abs_le.mp ha
  have hb_mem : b ∈ Icc (-1 : ℝ) 1 := abs_le.mp hb
  have hd : ∀ s ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun u ↦ Real.sign u * |u| ^ (5 / 2 : ℝ))
        ((5 / 2 : ℝ) * |s| ^ (3 / 2 : ℝ)) (Icc (-1) 1) s :=
    fun s _ ↦ (hasDerivAt_sign_abs_rpow_five_halves s).hasDerivWithinAt
  have hbnd : ∀ s ∈ Icc (-1 : ℝ) 1, ‖(5 / 2 : ℝ) * |s| ^ (3 / 2 : ℝ)‖ ≤ 5 / 2 := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hrp : |s| ^ (3 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hs) (by norm_num)).trans_eq (Real.one_rpow _)
    linarith
  simpa [Real.norm_eq_abs] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbnd hb_mem ha_mem

private lemma hasDerivAt_exp_sin_antideriv {ω : ℝ} (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp s * (Real.sin (ω * s) - ω * Real.cos (ω * s)) / (1 + ω ^ 2))
      (Real.exp t * Real.sin (ω * t)) t := by
  have h1w_ne : 1 + ω ^ 2 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul ω
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hcos : HasDerivAt (fun s : ℝ ↦ ω * Real.cos (ω * s)) (ω * (-Real.sin (ω * t) * ω)) t :=
    ((Real.hasDerivAt_cos (ω * t)).comp t hlin).const_mul ω
  refine (((Real.hasDerivAt_exp t).mul (hsin.sub hcos)).div_const (1 + ω ^ 2)).congr_deriv ?_
  dsimp only [Pi.sub_apply]
  field_simp [h1w_ne]
  ring

private lemma brockett_F1_decomp (γ ε : ℝ) (y : EuclideanSpace ℝ (Fin 10)) (t : ℝ) :
    closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε y t 1 + y 1 =
      γ * (oscillatingInput 4 brockettKappa (0, 1) ε 1 t * brockettVI 3 (0, 1) 1 y +
           oscillatingInput 4 brockettKappa (1, 2) ε 1 t * brockettVI 3 (1, 2) 1 y +
           oscillatingInput 4 brockettKappa (1, 3) ε 1 t * brockettVI 3 (1, 3) 1 y) := by
  have hg0_1 : brockettG0 y 1 = -y 1 := by simp [brockettG0_eq]
  have hf1 : ∀ k : Fin 4, brockettFields k y 1 = if k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [brockettFields_def]
  have hcl : closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε y t 1 =
      -y 1 + γ * ∑ I ∈ brockettPairs, ∑ k : Fin 4,
        oscillatingInput 4 brockettKappa I ε k t * (brockettVI 3 I k y * brockettFields k y 1) := by
    simp [closedLoopField_def, brockettGI_def, closedLoopOscField_def, hg0_1,
      WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hcl]
  dsimp only [brockettPairs_def]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.sum_univ_four, Fin.isValue, hf1, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one,
    add_zero, zero_add]
  have ho02 : oscillatingInput 4 brockettKappa (0, 2) ε 1 t = 0 := by simp
  have ho03 : oscillatingInput 4 brockettKappa (0, 3) ε 1 t = 0 := by simp
  have ho23 : oscillatingInput 4 brockettKappa (2, 3) ε 1 t = 0 := by simp
  rw [ho02, ho03, ho23]
  ring

private lemma brockett_bracket_coord_drift_le {D' : Set (EuclideanSpace ℝ (Fin 10))}
    {γ ε C_gron z : ℝ} (hC_pos : 0 < C_gron) (hz_pos : 0 < z)
    {x : ℝ → EuclideanSpace ℝ (Fin 10)} {x0 : EuclideanSpace ℝ (Fin 10)}
    (hx_init : x 0 = x0)
    (hsol : IsClassicalSolutionOn
      (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
      D' (Icc 0 ε) x)
    (hx_gron : ∀ t ∈ Icc 0 ε, ‖x t‖ ≤ C_gron * z)
    {r : Fin 10} (hr : 4 ≤ r.1) {t : ℝ} (ht : t ∈ Icc 0 ε) :
    |x t r - x0 r| ≤
      ε * (|γ| * (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
        (C_gron ^ (5 / 2 : ℝ) * C_gron)) * (z ^ (5 / 2 : ℝ) * z) := by
  set K_br := |γ| * (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
    (C_gron ^ (5 / 2 : ℝ) * C_gron)
  have hK_br_nn : 0 ≤ K_br :=
    mul_nonneg (mul_nonneg (abs_nonneg _)
      (div_nonneg (oscInputBoundConst_nonneg _ _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.rpow_nonneg hC_pos.le _) hC_pos.le)
  have hd_within : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun u ↦ x u r)
        (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x s) s r)
        (Icc 0 t) s := fun s hs ↦ by
    have hd := ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
      (x := x s)).comp_hasDerivAt s (hsol s ⟨hs.1, hs.2.trans ht.2⟩).2
    exact hd.hasDerivWithinAt
  have hbnd : ∀ s ∈ Icc 0 t,
      ‖closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x s) s r‖ ≤
        K_br * (z ^ (5 / 2 : ℝ) * z) := by
    intro s hs
    have hs_Icc : s ∈ Icc 0 ε := ⟨hs.1, hs.2.trans ht.2⟩
    have hnorm_xs : ‖x s‖ ≤ C_gron * z := hx_gron s hs_Icc
    have hg0_r : brockettG0 (x s) r = 0 := by fin_cases r <;> simp_all [brockettG0_eq]
    have hFr :
        closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x s) s r =
          γ * ∑ I ∈ brockettPairs, ∑ k : Fin 4,
            oscillatingInput 4 brockettKappa I ε k s * (brockettGI 3 I k (x s) r) := by
      simp [closedLoopField_def, hg0_r, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hFr, Real.norm_eq_abs, abs_mul]
    have hterm_le : ∀ I ∈ brockettPairs, ∀ k : Fin 4,
        |brockettGI 3 I k (x s) r| ≤ (C_gron ^ (5 / 2 : ℝ) * C_gron) * (z ^ (5 / 2 : ℝ) * z) := by
      intro I _ k
      rw [brockettGI_def, closedLoopOscField_def]
      change |brockettVI 3 I k (x s) * brockettFields k (x s) r| ≤ _
      rw [abs_mul]
      have h1 : |brockettVI 3 I k (x s)| ≤ C_gron ^ (5 / 2 : ℝ) * z ^ (5 / 2 : ℝ) :=
        (abs_brockettVI_p3_le_norm I k (x s)).trans
          ((Real.rpow_le_rpow (norm_nonneg _) hnorm_xs (by norm_num)).trans_eq
            (Real.mul_rpow hC_pos.le hz_pos.le))
      have h2 : |brockettFields k (x s) r| ≤ C_gron * z :=
        (abs_brockettFields_bracket_coord_le_norm k hr (x s)).trans hnorm_xs
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum_le : |∑ I ∈ brockettPairs, ∑ k : Fin 4,
        oscillatingInput 4 brockettKappa I ε k s * (brockettGI 3 I k (x s) r)| ≤
        (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
          ((C_gron ^ (5 / 2 : ℝ) * C_gron) * (z ^ (5 / 2 : ℝ) * z)) := by
      calc |∑ I ∈ brockettPairs, ∑ k : Fin 4,
            oscillatingInput 4 brockettKappa I ε k s * (brockettGI 3 I k (x s) r)|
          ≤ ∑ I ∈ brockettPairs, ∑ k : Fin 4,
              |oscillatingInput 4 brockettKappa I ε k s| * |brockettGI 3 I k (x s) r| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun I _ ↦ ?_)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [abs_mul]
        _ ≤ ∑ I ∈ brockettPairs, ∑ k : Fin 4,
              |oscillatingInput 4 brockettKappa I ε k s| *
                ((C_gron ^ (5 / 2 : ℝ) * C_gron) * (z ^ (5 / 2 : ℝ) * z)) :=
            Finset.sum_le_sum fun I hI ↦ Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hterm_le I hI k) (abs_nonneg _)
        _ = (∑ I ∈ brockettPairs, ∑ k : Fin 4, |oscillatingInput 4 brockettKappa I ε k s|) *
              ((C_gron ^ (5 / 2 : ℝ) * C_gron) * (z ^ (5 / 2 : ℝ) * z)) := by
            simp only [Finset.sum_mul]
        _ ≤ (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε) *
              ((C_gron ^ (5 / 2 : ℝ) * C_gron) * (z ^ (5 / 2 : ℝ) * z)) :=
            mul_le_mul_of_nonneg_right
              (oscillatingInput_sum_bound brockettPairs (by decide) brockettKappa ε s)
              (by positivity)
    exact (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)).trans_eq (by dsimp only [K_br]; ring)
  have hmvt := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hd_within hbnd
    ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩
  rw [hx_init, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmvt
  have hmul : K_br * (z ^ (5 / 2 : ℝ) * z) * t ≤ K_br * (z ^ (5 / 2 : ℝ) * z) * ε :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  linarith

private lemma brockett_x1_eps_variation_bound {D' : Set (EuclideanSpace ℝ (Fin 10))}
    {γ ε K_drift z : ℝ} (hε : 0 < ε) (_hK_drift_nn : 0 ≤ K_drift)
    (hz_pos : 0 < z) (hz_le1 : z ≤ 1)
    {x : ℝ → EuclideanSpace ℝ (Fin 10)} {x0 : EuclideanSpace ℝ (Fin 10)}
    (hx_init : x 0 = x0) (hx0_1 : x0 1 = 0) (hx0_4 : x0 4 = z) (hx0_7 : x0 7 = 0)
    (hx0_8 : x0 8 = 0)
    (hsol : IsClassicalSolutionOn
      (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
      D' (Icc 0 ε) x)
    (hx_le1 : ∀ t ∈ Icc 0 ε, ∀ i : Fin 10, |x t i| ≤ 1)
    (hdrift : ∀ {r : Fin 10}, 4 ≤ r.1 → ∀ t ∈ Icc 0 ε,
      |x t r - x0 r| ≤ K_drift * (z ^ (5 / 2 : ℝ) * z)) :
    let ω := 2 * Real.pi / ε
    let B_osc1 := 2 * Real.sqrt (6 * Real.pi / ε)
    |Real.exp ε * x ε 1 -
      γ * Real.sqrt (2 * Real.pi / ε) * (ω * (Real.exp ε - 1) / (1 + ω ^ 2)) * z ^ (5 / 2 : ℝ)| ≤
      ε * (Real.exp ε * |γ| * B_osc1 * ((5 / 2 + 2) * K_drift)) * (z ^ (5 / 2 : ℝ) * z) := by
  intro ω B_osc1
  have hB_pos : 0 < B_osc1 :=
    mul_pos two_pos (Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) Real.pi_pos) hε))
  set K_rem := Real.exp ε * |γ| * B_osc1 * ((5 / 2 + 2) * K_drift)
  set H : ℝ → ℝ := fun s ↦ Real.exp s * (Real.sin (ω * s) - ω * Real.cos (ω * s)) / (1 + ω ^ 2)
  set c_main : ℝ := -γ * Real.sqrt (2 * Real.pi / ε) * z ^ (5 / 2 : ℝ)
  set Δ : ℝ → ℝ := fun s ↦ Real.exp s * x s 1 - c_main * (H s - H 0)
  have hΔ0 : Δ 0 = 0 := by simp [Δ, hx_init, hx0_1]
  have hΔ_deriv : ∀ t ∈ Icc 0 ε,
      HasDerivAt Δ
        (Real.exp t *
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x t) t 1 +
            x t 1) -
          c_main * (Real.exp t * Real.sin (ω * t))) t := by
    intro t ht
    have hd_x1 : HasDerivAt (fun s ↦ x s 1)
        (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x t) t 1) t :=
      ((EuclideanSpace.proj (1 : Fin 10) : EuclideanSpace ℝ (Fin 10) →L[ℝ] ℝ).hasFDerivAt
        (x := x t)).comp_hasDerivAt t (hsol t ht).2
    have hd1 := (Real.hasDerivAt_exp t).mul hd_x1
    have hd2 : HasDerivAt (fun s ↦ c_main * (H s - H 0))
        (c_main * (Real.exp t * Real.sin (ω * t))) t := by
      simpa [H] using ((hasDerivAt_exp_sin_antideriv (ω := ω) t).sub_const (H 0)).const_mul c_main
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hΔ_rhs_le : ∀ t ∈ Icc 0 ε,
      ‖Real.exp t *
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x t) t 1 +
            x t 1) -
          c_main * (Real.exp t * Real.sin (ω * t))‖ ≤
        K_rem * (z ^ (5 / 2 : ℝ) * z) := by
    intro t ht
    have hosc01_main :
        γ * oscillatingInput 4 brockettKappa (0, 1) ε 1 t *
            (-(1 / Real.sqrt 2) * z ^ (5 / 2 : ℝ)) =
          c_main * Real.sin (ω * t) := by
      simp only [oscillatingInput_def, Fin.reduceEq, ↓reduceIte, brockettKappa_01, Nat.cast_one,
        one_mul, c_main, ω]
      have hsq : 2 * Real.sqrt (Real.pi / ε) * (1 / Real.sqrt 2) = Real.sqrt (2 * Real.pi / ε) := by
        have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
        have hrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        rw [mul_div_assoc 2 Real.pi ε, Real.sqrt_mul zero_le_two]
        calc 2 * Real.sqrt (Real.pi / ε) * (1 / Real.sqrt 2)
            = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (Real.pi / ε) / Real.sqrt 2 := by
              rw [← h2]; ring
          _ = Real.sqrt 2 * Real.sqrt (Real.pi / ε) := by field_simp [hrt2_ne]
      calc γ * (2 * Real.sqrt (Real.pi / ε) * Real.sin (2 * Real.pi / ε * t)) *
            (-(1 / Real.sqrt 2) * z ^ (5 / 2 : ℝ))
          = -γ * (2 * Real.sqrt (Real.pi / ε) * (1 / Real.sqrt 2)) * z ^ (5 / 2 : ℝ) *
              Real.sin (2 * Real.pi / ε * t) := by ring
        _ = -γ * Real.sqrt (2 * Real.pi / ε) * z ^ (5 / 2 : ℝ) *
              Real.sin (2 * Real.pi / ε * t) := by rw [hsq]
    have hv01 : brockettVI 3 (0, 1) 1 (x t) =
        -(1 / Real.sqrt 2) * (Real.sign (x t 4) * |x t 4| ^ (5 / 2 : ℝ)) :=
      congrFun (brockettVI_p3_snd (I := (0, 1)) (by decide)) (x t)
    have hv12 : brockettVI 3 (1, 2) 1 (x t) = (1 / Real.sqrt 2) * |x t 7| ^ (5 / 2 : ℝ) :=
      congrFun (brockettVI_p3_fst (I := (1, 2)) (by decide)) (x t)
    have hv13 : brockettVI 3 (1, 3) 1 (x t) = (1 / Real.sqrt 2) * |x t 8| ^ (5 / 2 : ℝ) :=
      congrFun (brockettVI_p3_fst (I := (1, 3)) (by decide)) (x t)
    have hz_sign : z ^ (5 / 2 : ℝ) = Real.sign z * |z| ^ (5 / 2 : ℝ) := by
      rw [Real.sign_of_pos hz_pos, abs_of_pos hz_pos, one_mul]
    have hdiff_expr :
        Real.exp t *
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε (x t) t 1 +
            x t 1) -
          c_main * (Real.exp t * Real.sin (ω * t)) =
        Real.exp t * γ * (oscillatingInput 4 brockettKappa (0, 1) ε 1 t *
            (-(1 / Real.sqrt 2) *
              (Real.sign (x t 4) * |x t 4| ^ (5 / 2 : ℝ) - Real.sign z * |z| ^ (5 / 2 : ℝ))) +
          oscillatingInput 4 brockettKappa (1, 2) ε 1 t * brockettVI 3 (1, 2) 1 (x t) +
          oscillatingInput 4 brockettKappa (1, 3) ε 1 t * brockettVI 3 (1, 3) 1 (x t)) := by
      have hosc01_eq : c_main * (Real.exp t * Real.sin (ω * t)) =
          Real.exp t * (γ * oscillatingInput 4 brockettKappa (0, 1) ε 1 t *
            (-(1 / Real.sqrt 2) * (Real.sign z * |z| ^ (5 / 2 : ℝ)))) := by
        rw [← hz_sign]
        calc c_main * (Real.exp t * Real.sin (ω * t))
            = Real.exp t * (c_main * Real.sin (ω * t)) := by ring
          _ = Real.exp t * (γ * oscillatingInput 4 brockettKappa (0, 1) ε 1 t *
                (-(1 / Real.sqrt 2) * z ^ (5 / 2 : ℝ))) := by rw [← hosc01_main]
      rw [brockett_F1_decomp, hv01, hosc01_eq]
      ring
    have hosc_b1 : ∀ I ∈ ({(0, 1), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)),
        |oscillatingInput 4 brockettKappa I ε 1 t| ≤ B_osc1 := by
      intro I hI
      have hle6 : (brockettKappa I : ℝ) ≤ 6 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hI
        rcases hI with rfl | rfl | rfl <;> norm_num [brockettKappa_def]
      have hmod : |oscillatingInput 4 brockettKappa I ε 1 t| ≤
          2 * Real.sqrt ((brockettKappa I : ℝ) * Real.pi / ε) := by
        simp only [oscillatingInput_def]
        split_ifs
        · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq
            (mul_one _)
        · rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq
            (mul_one _)
        · simp
      refine hmod.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle6 Real.pi_pos.le) hε.le
    have h1_sqrt2 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr zero_lt_two), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt one_le_two
    have he4 : |-(1 / Real.sqrt 2) *
        (Real.sign (x t 4) * |x t 4| ^ (5 / 2 : ℝ) - Real.sign z * |z| ^ (5 / 2 : ℝ))| ≤
        (5 / 2) * (K_drift * (z ^ (5 / 2 : ℝ) * z)) := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two))]
      have hlip := sign_abs_rpow_five_halves_lip (hx_le1 t ht 4)
        (by rw [abs_of_pos hz_pos]; exact hz_le1)
      have hdr := hdrift (r := 4) (by decide) t ht
      rw [hx0_4] at hdr
      calc (1 / Real.sqrt 2) *
            |Real.sign (x t 4) * |x t 4| ^ (5 / 2 : ℝ) - Real.sign z * |z| ^ (5 / 2 : ℝ)|
          ≤ 1 * ((5 / 2) * |x t 4 - z|) :=
            mul_le_mul h1_sqrt2 hlip (abs_nonneg _) zero_le_one
        _ ≤ (5 / 2) * (K_drift * (z ^ (5 / 2 : ℝ) * z)) := by linarith
    have he_r : ∀ (I : Fin 4 × Fin 4) (r : Fin 10),
        brockettVI 3 I 1 (x t) = (1 / Real.sqrt 2) * |x t r| ^ (5 / 2 : ℝ) →
        4 ≤ r.1 → x0 r = 0 →
        |brockettVI 3 I 1 (x t)| ≤ K_drift * (z ^ (5 / 2 : ℝ) * z) := by
      intro I r hv hr hx0r
      rw [hv, abs_mul, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr zero_lt_two)),
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow_le_abs : |x t r| ^ (5 / 2 : ℝ) ≤ |x t r| := by
        by_cases h0 : x t r = 0
        · simp [h0]
        · exact (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr h0) (hx_le1 t ht r)
            (by norm_num)).trans_eq (Real.rpow_one _)
      have hdr := hdrift hr t ht
      rw [hx0r, sub_zero] at hdr
      calc (1 / Real.sqrt 2) * |x t r| ^ (5 / 2 : ℝ)
          ≤ 1 * |x t r| :=
            mul_le_mul h1_sqrt2 hpow_le_abs (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
        _ ≤ K_drift * (z ^ (5 / 2 : ℝ) * z) := by linarith
    have he7 := he_r (1, 2) 7 hv12 (by decide) hx0_7
    have he8 := he_r (1, 3) 8 hv13 (by decide) hx0_8
    rw [Real.norm_eq_abs, hdiff_expr, abs_mul, abs_mul, abs_of_pos (Real.exp_pos t)]
    have hinner_le :
        |oscillatingInput 4 brockettKappa (0, 1) ε 1 t *
            (-(1 / Real.sqrt 2) *
              (Real.sign (x t 4) * |x t 4| ^ (5 / 2 : ℝ) - Real.sign z * |z| ^ (5 / 2 : ℝ))) +
          oscillatingInput 4 brockettKappa (1, 2) ε 1 t * brockettVI 3 (1, 2) 1 (x t) +
          oscillatingInput 4 brockettKappa (1, 3) ε 1 t * brockettVI 3 (1, 3) 1 (x t)| ≤
        B_osc1 * ((5 / 2 + 2) * K_drift * (z ^ (5 / 2 : ℝ) * z)) := by
      have htri := (abs_add_le
        (oscillatingInput 4 brockettKappa (0, 1) ε 1 t *
          (-(1 / Real.sqrt 2) *
            (Real.sign (x t 4) * |x t 4| ^ (5 / 2 : ℝ) - Real.sign z * |z| ^ (5 / 2 : ℝ))) +
          oscillatingInput 4 brockettKappa (1, 2) ε 1 t * brockettVI 3 (1, 2) 1 (x t))
        (oscillatingInput 4 brockettKappa (1, 3) ε 1 t * brockettVI 3 (1, 3) 1 (x t))).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      refine htri.trans ?_
      have hb01 := (abs_mul (oscillatingInput 4 brockettKappa (0, 1) ε 1 t) _).trans_le
        (mul_le_mul (hosc_b1 (0, 1) (by decide)) he4 (abs_nonneg _) hB_pos.le)
      have hb12 := (abs_mul (oscillatingInput 4 brockettKappa (1, 2) ε 1 t) _).trans_le
        (mul_le_mul (hosc_b1 (1, 2) (by decide)) he7 (abs_nonneg _) hB_pos.le)
      have hb13 := (abs_mul (oscillatingInput 4 brockettKappa (1, 3) ε 1 t) _).trans_le
        (mul_le_mul (hosc_b1 (1, 3) (by decide)) he8 (abs_nonneg _) hB_pos.le)
      linarith
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (abs_nonneg _))
      hinner_le (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [K_rem]; ring)
  have hmvt := (convex_Icc 0 ε).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hΔ_deriv t ht).hasDerivWithinAt) hΔ_rhs_le ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩
  rw [hΔ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε] at hmvt
  have hH_diff : H ε - H 0 = -(ω * (Real.exp ε - 1) / (1 + ω ^ 2)) := by
    dsimp only [H]
    have hωε : ω * ε = 2 * Real.pi := by dsimp only [ω]; field_simp [hε.ne']
    rw [hωε, mul_zero, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero,
      Real.exp_zero]
    ring
  have hΔ_eq : Δ ε = Real.exp ε * x ε 1 -
      γ * Real.sqrt (2 * Real.pi / ε) * (ω * (Real.exp ε - 1) / (1 + ω ^ 2)) *
        z ^ (5 / 2 : ℝ) := by
    dsimp only [Δ, c_main]
    rw [hH_diff]
    ring
  rw [← hΔ_eq]
  linarith

/-! ### 3. Erratum 4: Refutation of `hrem` for `brockettLyapunov 3` (`¬ hrem`) -/

/-- **Erratum 4 counterexample (`arXiv:2503.18006v1`, Section 3 vs Theorem 1 `iii)`)**:
For the paper's quadratic-planar Lyapunov candidate `brockettLyapunov 3`
(`V(x) = (1/2) ∑_{j=0}^3 x_j² + (1/6) ∑_{j=4}^9 x_j⁶`), on **every** domain `D' ⊆ ℝ¹⁰`
containing `0` in its interior, Theorem 1's remainder bound `iii)` (`|r(x⁰, ε, γ)| ≤ -c_r W(x⁰)`)
is **false** for every nonzero gain `γ ≠ 0`, every `ε̄ > 0`, and every `c_r > 0`. -/
theorem brockett_erratum_p3_not_hrem
    {D' : Set (EuclideanSpace ℝ (Fin 10))}
    (h0_int : (0 : EuclideanSpace ℝ (Fin 10)) ∈ interior D')
    {γ ε_bar c_r : ℝ} (hγ : γ ≠ 0) (hε_bar : 0 < ε_bar) (hc_r : 0 < c_r) :
    ¬ (∀ x0 ∈ D', ∀ ε ∈ Ioc 0 ε_bar, ∀ x : ℝ → EuclideanSpace ℝ (Fin 10),
        x 0 = x0 →
        IsClassicalSolutionOn
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
          D' (Icc 0 ε) x →
        |((brockettLyapunov 3 (x ε) - brockettLyapunov 3 x0) / ε -
          lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ x0) /
          Real.sqrt ε| ≤
          -c_r * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
            (brockettLyapunov 3) γ x0) := by
  intro hrem
  have hε : 0 < ε_bar := hε_bar
  obtain ⟨r₀, hr₀, hball_D'⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp h0_int)
  set R := min r₀ 1
  have hR_pos : 0 < R := lt_min hr₀ zero_lt_one
  have hR_le_one : R ≤ 1 := min_le_right _ _
  have hball_R_D' : Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) R ⊆ D' :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_D'
  obtain ⟨δ, hδ_pos, hδ_le_R, C_gron, hC_ge1, hloc⟩ :=
    brockett_p3_exists_local_classicalSolution hR_pos γ hε ⟨hε.le, le_rfl⟩
  have hC_pos : 0 < C_gron := lt_of_lt_of_le zero_lt_one hC_ge1
  set ω := 2 * Real.pi / ε_bar
  have hω_pos : 0 < ω := div_pos (mul_pos two_pos Real.pi_pos) hε
  set K_drift := ε_bar * (|γ| * (oscInputBoundConst brockettPairs brockettKappa / Real.sqrt ε_bar) *
    (C_gron ^ (5 / 2 : ℝ) * C_gron))
  have hK_drift_nn : 0 ≤ K_drift :=
    mul_nonneg hε.le (mul_nonneg (mul_nonneg (abs_nonneg _)
      (div_nonneg (oscInputBoundConst_nonneg _ _) (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.rpow_nonneg hC_pos.le _) hC_pos.le))
  set B_osc1 := 2 * Real.sqrt (6 * Real.pi / ε_bar)
  set K_rem := Real.exp ε_bar * |γ| * B_osc1 * ((5 / 2 + 2) * K_drift)
  have hK_rem_nn : 0 ≤ K_rem := by positivity
  have hexp_gt1 : 1 < Real.exp ε_bar := Real.one_lt_exp_iff.mpr hε
  set M_amp := |γ| * Real.sqrt (2 * Real.pi / ε_bar) * (ω * (Real.exp ε_bar - 1) / (1 + ω ^ 2))
  have hM_amp_pos : 0 < M_amp := by
    have hγ_pos : 0 < |γ| := abs_pos.mpr hγ
    have hsq_pos : 0 < Real.sqrt (2 * Real.pi / ε_bar) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos two_pos Real.pi_pos) hε)
    have hfrac_pos : 0 < ω * (Real.exp ε_bar - 1) / (1 + ω ^ 2) :=
      div_pos (mul_pos hω_pos (sub_pos.mpr hexp_gt1)) (by positivity)
    positivity
  set A := Real.exp (-ε_bar) * M_amp
  have hA_pos : 0 < A := mul_pos (Real.exp_pos _) hM_amp_pos
  set z₁ := δ / 2
  set z₂ := M_amp / (2 * (ε_bar * K_rem + 1))
  set z₃ := 3 * A ^ 2 / 8
  set z₄ := (A ^ 2 / (32 * ε_bar * Real.sqrt ε_bar * c_r * γ ^ 2)) ^ (1 / 5 : ℝ)
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
  have hsqrt_pos : 0 < Real.sqrt ε_bar := Real.sqrt_pos.mpr hε
  have hz_pos : 0 < min (min z₁ z₂) (min z₃ z₄) :=
    lt_min (lt_min (half_pos hδ_pos) (div_pos hM_amp_pos (by positivity)))
      (lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hA_pos)
        (by positivity)) _))
  set z := min (min z₁ z₂) (min z₃ z₄)
  have hz_le_z1 : z ≤ z₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hz_le_z2 : z ≤ z₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hz_le_z3 : z ≤ z₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hz_le_z4 : z ≤ z₄ := (min_le_right _ _).trans (min_le_right _ _)
  have hz_lt_δ : z < δ := by dsimp only [z₁] at hz_le_z1; linarith
  have hz_le1 : z ≤ 1 := hz_lt_δ.le.trans (hδ_le_R.trans hR_le_one)
  let x0 : EuclideanSpace ℝ (Fin 10) := vecOf ![0, 0, 0, 0, z, 0, 0, 0, 0, 0]
  have hx0_norm : ‖x0‖ = z := by
    rw [EuclideanSpace.norm_eq, sum_fin10]
    simp [x0, vecOf_apply, Real.sqrt_sq hz_pos.le]
  have hx0_ball_δ : x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) δ := by
    simpa [Metric.mem_ball, hx0_norm] using hz_lt_δ
  obtain ⟨x, hx_init, hsol_R, hx_gron⟩ := hloc x0 hx0_ball_δ
  have hsol_D' : IsClassicalSolutionOn
      (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε_bar)
      D' (Icc 0 ε_bar) x :=
    fun t ht ↦ ⟨hball_R_D' (hsol_R t ht).1, (hsol_R t ht).2⟩
  have hx0_D' : x0 ∈ D' := hball_R_D' (Metric.ball_subset_ball hδ_le_R hx0_ball_δ)
  have hx_le1 : ∀ t ∈ Icc 0 ε_bar, ∀ i : Fin 10, |x t i| ≤ 1 := fun t ht i ↦ by
    have hlt_R : ‖x t‖ < R := by simpa [Metric.mem_ball] using (hsol_R t ht).1
    exact (PiLp.norm_apply_le (x t) i).trans (hlt_R.le.trans hR_le_one)
  have hx_gron_z : ∀ t ∈ Icc 0 ε_bar, ‖x t‖ ≤ C_gron * z := by
    intro t ht; simpa [hx0_norm] using hx_gron t ht
  have hvar := brockett_x1_eps_variation_bound hε hK_drift_nn hz_pos hz_le1 hx_init
    (by simp [x0]) (by simp [x0]) (by simp [x0]) (by simp [x0]) hsol_R hx_le1
    (fun hr t ht ↦ brockett_bracket_coord_drift_le hC_pos hz_pos hx_init hsol_R hx_gron_z hr ht)
  -- Deduce `|x ε_bar 1| ≥ (A / 2) z^{5/2}`
  set main_term := γ * Real.sqrt (2 * Real.pi / ε_bar) * (ω * (Real.exp ε_bar - 1) / (1 + ω ^ 2)) *
    z ^ (5 / 2 : ℝ)
  have habs_main : |main_term| = M_amp * z ^ (5 / 2 : ℝ) := by
    dsimp only [main_term, M_amp]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (div_pos (mul_pos hω_pos (sub_pos.mpr hexp_gt1)) (by positivity)),
      abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
  have hexp_x1_ge : (M_amp / 2) * z ^ (5 / 2 : ℝ) ≤ Real.exp ε_bar * |x ε_bar 1| := by
    have hrev := abs_sub_abs_le_abs_sub main_term (main_term - Real.exp ε_bar * x ε_bar 1)
    have hcancel : main_term - (main_term - Real.exp ε_bar * x ε_bar 1) =
        Real.exp ε_bar * x ε_bar 1 := by ring
    have hcomm : |main_term - Real.exp ε_bar * x ε_bar 1| =
        |Real.exp ε_bar * x ε_bar 1 - main_term| := abs_sub_comm _ _
    rw [hcancel, hcomm, habs_main, abs_mul, abs_of_pos (Real.exp_pos _)] at hrev
    have herr_le : ε_bar * K_rem * (z ^ (5 / 2 : ℝ) * z) ≤ (M_amp / 2) * z ^ (5 / 2 : ℝ) := by
      have hz_small : ε_bar * K_rem * z ≤ M_amp / 2 := by
        have hz2' : z * (2 * (ε_bar * K_rem + 1)) ≤ M_amp :=
          (le_div_iff₀ (by positivity)).mp hz_le_z2
        nlinarith [hz_pos]
      calc ε_bar * K_rem * (z ^ (5 / 2 : ℝ) * z)
          = (ε_bar * K_rem * z) * z ^ (5 / 2 : ℝ) := by ring
        _ ≤ (M_amp / 2) * z ^ (5 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hz_small (Real.rpow_nonneg hz_pos.le _)
    dsimp only at hvar
    dsimp only [main_term, K_rem, ω, B_osc1] at hrev herr_le
    linarith [hvar]
  have hx1_ge : (A / 2) * z ^ (5 / 2 : ℝ) ≤ |x ε_bar 1| := by
    have hm := mul_le_mul_of_nonneg_left hexp_x1_ge (Real.exp_pos (-ε_bar)).le
    have hexp_inv : Real.exp (-ε_bar) * Real.exp ε_bar = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (A / 2) * z ^ (5 / 2 : ℝ)
        = Real.exp (-ε_bar) * ((M_amp / 2) * z ^ (5 / 2 : ℝ)) := by dsimp only [A]; ring
      _ ≤ Real.exp (-ε_bar) * (Real.exp ε_bar * |x ε_bar 1|) := hm
      _ = (Real.exp (-ε_bar) * Real.exp ε_bar) * |x ε_bar 1| := by ring
      _ = |x ε_bar 1| := by rw [hexp_inv, one_mul]
  -- Deduce `V(x(ε_bar)) - V(x0) ≥ (A² / 16) z⁵` while `-W(x0) = γ² z¹⁰`
  have hz5_sq : (z ^ (5 / 2 : ℝ)) ^ 2 = z ^ 5 := by
    rw [← Real.rpow_natCast (z ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul hz_pos.le]; norm_num
  have hVx_eps : (A ^ 2 / 8) * z ^ 5 ≤ brockettLyapunov 3 (x ε_bar) := by
    have hsq : ((A / 2) * z ^ (5 / 2 : ℝ)) ^ 2 ≤ |x ε_bar 1| ^ 2 :=
      pow_le_pow_left₀ (by positivity) hx1_ge 2
    rw [sq_abs, mul_pow, hz5_sq] at hsq
    have hV_ge : (1 / 2) * x ε_bar 1 ^ 2 ≤ brockettLyapunov 3 (x ε_bar) := by
      simp only [brockettLyapunov_def]
      have htail_nn : 0 ≤ (1 / (2 * (3 : ℝ))) * (|x ε_bar 4| ^ (2 * (3 : ℝ)) +
          |x ε_bar 5| ^ (2 * (3 : ℝ)) + |x ε_bar 6| ^ (2 * (3 : ℝ)) +
          |x ε_bar 7| ^ (2 * (3 : ℝ)) + |x ε_bar 8| ^ (2 * (3 : ℝ)) +
          |x ε_bar 9| ^ (2 * (3 : ℝ))) := by positivity
      linarith [sq_nonneg (x ε_bar 0), sq_nonneg (x ε_bar 2), sq_nonneg (x ε_bar 3), htail_nn]
    linarith
  have hVx0 : brockettLyapunov 3 x0 = (1 / 6) * z ^ 6 := by
    simp only [brockettLyapunov_def, x0, vecOf_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [abs_of_pos hz_pos, show (2 * (3 : ℝ)) = (6 : ℕ) by norm_num, Real.rpow_natCast, abs_zero,
      Real.zero_rpow (by norm_num)]
    ring
  have hV_diff : (A ^ 2 / 16) * z ^ 5 ≤ brockettLyapunov 3 (x ε_bar) - brockettLyapunov 3 x0 := by
    have hz6_le : (1 / 6) * z ^ 6 ≤ (A ^ 2 / 16) * z ^ 5 := by
      have hz_bound : (1 / 6) * z ≤ A ^ 2 / 16 := by
        dsimp only [z₃] at hz_le_z3; linarith
      calc (1 / 6) * z ^ 6 = ((1 / 6) * z) * z ^ 5 := by ring
        _ ≤ (A ^ 2 / 16) * z ^ 5 := mul_le_mul_of_nonneg_right hz_bound (by positivity)
    rw [hVx0]; linarith
  have hW_x0 :
      lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ x0 =
        -γ ^ 2 * z ^ 10 := by
    have h := brockett_lyapunovMainPart_p3_e0_e4 γ 0 z
    dsimp only at h; simpa [x0] using h
  have hrem_inst := hrem x0 hx0_D' ε_bar ⟨hε, le_rfl⟩ x hx_init hsol_D'
  rw [hW_x0] at hrem_inst
  have hlhs_ge :
      (A ^ 2 / (16 * ε_bar * Real.sqrt ε_bar)) * z ^ 5 ≤
        |((brockettLyapunov 3 (x ε_bar) - brockettLyapunov 3 x0) / ε_bar - -γ ^ 2 * z ^ 10) /
          Real.sqrt ε_bar| := by
    have hnum_ge : (A ^ 2 / 16) * z ^ 5 / ε_bar ≤
        (brockettLyapunov 3 (x ε_bar) - brockettLyapunov 3 x0) / ε_bar - -γ ^ 2 * z ^ 10 := by
      have hdiv := div_le_div_of_nonneg_right hV_diff hε.le
      have hnn : 0 ≤ γ ^ 2 * z ^ 10 := by positivity
      linarith
    have hquot_ge := div_le_div_of_nonneg_right hnum_ge hsqrt_pos.le
    exact (le_trans (le_of_eq (by ring)) hquot_ge).trans (le_abs_self _)
  have hrhs_lt : -c_r * (-γ ^ 2 * z ^ 10) < (A ^ 2 / (16 * ε_bar * Real.sqrt ε_bar)) * z ^ 5 := by
    have hz5_le : z ^ 5 ≤ A ^ 2 / (32 * ε_bar * Real.sqrt ε_bar * c_r * γ ^ 2) := by
      have h1 := pow_le_pow_left₀ hz_pos.le hz_le_z4 5
      refine h1.trans_eq ?_
      dsimp only [z₄]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 5 : ℝ) * (5 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hz5_pos : 0 < z ^ 5 := by positivity
    have hprod_le : c_r * γ ^ 2 * z ^ 5 ≤ A ^ 2 / (32 * ε_bar * Real.sqrt ε_bar) := by
      refine (mul_le_mul_of_nonneg_left hz5_le (mul_pos hc_r hγ2_pos).le).trans_eq ?_
      field_simp [hε.ne', hsqrt_pos.ne', hc_r.ne', hγ2_pos.ne']
    have hstrict : c_r * γ ^ 2 * z ^ 5 < A ^ 2 / (16 * ε_bar * Real.sqrt ε_bar) := by
      have hpos_t : 0 < A ^ 2 / (32 * ε_bar * Real.sqrt ε_bar) := by positivity
      have htwo : A ^ 2 / (16 * ε_bar * Real.sqrt ε_bar) =
          2 * (A ^ 2 / (32 * ε_bar * Real.sqrt ε_bar)) := by ring
      linarith
    calc -c_r * (-γ ^ 2 * z ^ 10) = (c_r * γ ^ 2 * z ^ 5) * z ^ 5 := by ring
      _ < (A ^ 2 / (16 * ε_bar * Real.sqrt ε_bar)) * z ^ 5 :=
          mul_lt_mul_of_pos_right hstrict hz5_pos
  linarith

/-- Specialization of `brockett_erratum_p3_not_hrem` to `D' = Metric.ball 0 1`: the remainder
hypothesis `hrem` on `Metric.ball 0 1` for `brockettLyapunov 3` is unconditionally `False` for
every `γ ≠ 0`, `ε̄ > 0`, `c_r > 0`. -/
theorem brockett_erratum_p3_not_hrem_ball
    {γ ε_bar c_r : ℝ} (hγ : γ ≠ 0) (hε_bar : 0 < ε_bar) (hc_r : 0 < c_r) :
    ¬ (∀ x0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) 1,
        ∀ ε ∈ Ioc 0 ε_bar, ∀ x : ℝ → EuclideanSpace ℝ (Fin 10),
        x 0 = x0 →
        IsClassicalSolutionOn
          (closedLoopField brockettPairs brockettKappa brockettG0 (brockettGI 3) γ ε)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 10)) 1) (Icc 0 ε) x →
        |((brockettLyapunov 3 (x ε) - brockettLyapunov 3 x0) / ε -
          lyapunovMainPart brockettPairs brockettG0 (brockettGI 3) (brockettLyapunov 3) γ x0) /
          Real.sqrt ε| ≤
          -c_r * lyapunovMainPart brockettPairs brockettG0 (brockettGI 3)
            (brockettLyapunov 3) γ x0) :=
  brockett_erratum_p3_not_hrem
    (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.mem_ball_self zero_lt_one)
    hγ hε_bar hc_r

end Papers.arxiv_2503_18006
