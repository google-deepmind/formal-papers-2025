module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2506_21730.GradientAlgorithmsDefs
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Inertial Gradient Algorithms: Polyak–Łojasiewicz Convergence Rates

This module formalizes under standard Lean axioms the two-regime linear-then-`O(1 / k^{2 α})`
suboptimality bound and the asymptotic `o(1 / k^{2 α})` convergence rate for `(AGM)` and `(NAG)`
under convexity and the Polyak–Łojasiewicz inequality from Section 3.2 (Theorem 3.3 and Remark 3.4)
of Zepeng Wang and Juan Peypouquet, *"Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping"*
(`arXiv:2506.21730v2`, `2025-07-17`).

## Main declarations

* `Papers.arxiv_2506_21730.agmPLTurnIndex`,
  `Papers.arxiv_2506_21730.agmPLTurnIndex_def`,
  `Papers.arxiv_2506_21730.agmPLTurnIndex_zero_alpha`,
  `Papers.arxiv_2506_21730.agmPLTurnIndex_zero_mu`,
  `Papers.arxiv_2506_21730.agmPLTurnIndex_zero_step`,
  `Papers.arxiv_2506_21730.isGreatest_agmPLTurnIndex`.
* `Papers.arxiv_2506_21730.agm_suboptimality_le_of_isGreatest`,
  `Papers.arxiv_2506_21730.agm_suboptimality_le_of_isPolyakLojasiewicz`.
* `Papers.arxiv_2506_21730.agm_suboptimality_isLittleO_of_isPolyakLojasiewicz`,
  `Papers.arxiv_2506_21730.nag_suboptimality_isLittleO_of_isPolyakLojasiewicz`.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, `2025-07-17`):

* Section 3.2, Theorem 3.3 and Remark 3.4 (lines 437–522):
  `agmPLTurnIndex`, `isGreatest_agmPLTurnIndex`, `agm_suboptimality_le_of_isGreatest`,
  `agm_suboptimality_le_of_isPolyakLojasiewicz`,
  `agm_suboptimality_isLittleO_of_isPolyakLojasiewicz`,
  `nag_suboptimality_isLittleO_of_isPolyakLojasiewicz`.

## Formalization notes

* In Theorem 3.3, `[1 + μ h^2 (2 - γ)]^{K - 1}` is formalized via integer `zpow` `^ ((K : ℤ) - 1)`
  so the `K = 0` case holds without natural-number subtraction truncation, and the unused
  hypothesis `μ < L` is dropped.
-/
public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter Set Topology
open scoped Asymptotics RealInnerProductSpace

/-! ### Convexity and Polyak–Łojasiewicz convergence rates (Theorem 3.3 and Remark 3.4) -/

section PolyakLojasiewicz

/-- Explicit integer transition index
`K = ⌊α (1 + √(1 + μ h^2 (2 - γ))) / (μ h^2 (2 - γ))⌋₊` separating the linear and `O(1 / k^{2 α})`
regimes of `(AGM)` under the Polyak–Łojasiewicz inequality. -/
def agmPLTurnIndex (α γ μ h : ℝ) : ℕ :=
  Nat.floor (α * (1 + Real.sqrt (1 + μ * h ^ 2 * (2 - γ))) / (μ * h ^ 2 * (2 - γ)))

/-- Defining formula for `Papers.arxiv_2506_21730.agmPLTurnIndex`. -/
theorem agmPLTurnIndex_def (α γ μ h : ℝ) :
    agmPLTurnIndex α γ μ h =
      Nat.floor (α * (1 + Real.sqrt (1 + μ * h ^ 2 * (2 - γ))) / (μ * h ^ 2 * (2 - γ))) := by
  unfold agmPLTurnIndex; rfl
@[simp, grind =] theorem agmPLTurnIndex_zero_alpha (γ μ h : ℝ) : agmPLTurnIndex 0 γ μ h = 0 := by
  simp [agmPLTurnIndex_def]
@[simp, grind =] theorem agmPLTurnIndex_zero_mu (α γ h : ℝ) : agmPLTurnIndex α γ 0 h = 0 := by
  simp [agmPLTurnIndex_def]
@[simp, grind =] theorem agmPLTurnIndex_zero_step (α γ μ : ℝ) : agmPLTurnIndex α γ μ 0 = 0 := by
  simp [agmPLTurnIndex_def]

/-- For `0 < α`, `0 < μ`, `0 < h`, and `γ < 2`, `agmPLTurnIndex α γ μ h` is the greatest integer
`K : ℤ` satisfying `μ * h ^ 2 * (2 - γ) * K ^ 2 - 2 * α * K - α ^ 2 ≤ 0`. -/
theorem isGreatest_agmPLTurnIndex {α γ μ h : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hh : 0 < h) (hγ : γ < 2) :
    IsGreatest {K : ℤ | μ * h ^ 2 * (2 - γ) * (K : ℝ) ^ 2 - 2 * α * (K : ℝ) - α ^ 2 ≤ 0}
      (agmPLTurnIndex α γ μ h : ℤ) := by
  set c := μ * h ^ 2 * (2 - γ)
  have hc : 0 < c := by dsimp only [c]; have : 0 < 2 - γ := sub_pos.2 hγ; positivity
  set s := Real.sqrt (1 + c)
  have hs_sq : s ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  have hs_gt : 1 < s := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  set rPos := α * (1 + s) / c
  set rNeg := α * (1 - s) / c
  have hrPos : 0 < rPos := div_pos (mul_pos hα (by linarith)) hc
  have hrNeg : rNeg < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα (by linarith)) hc
  have hfac : ∀ t : ℝ, c * t ^ 2 - 2 * α * t - α ^ 2 = c * (t - rNeg) * (t - rPos) := fun t ↦ by
    have hprod : (c * t - α * (1 - s)) * (c * t - α * (1 + s)) =
        c * (c * t ^ 2 - 2 * α * t - α ^ 2) := by
      calc (c * t - α * (1 - s)) * (c * t - α * (1 + s))
          = c ^ 2 * t ^ 2 - 2 * α * c * t + α ^ 2 * (1 - s ^ 2) := by ring
        _ = c * (c * t ^ 2 - 2 * α * t - α ^ 2) := by rw [hs_sq]; ring
    have hr : c * (t - rNeg) * (t - rPos) =
        (c * t - α * (1 - s)) * (c * t - α * (1 + s)) / c := by
      dsimp only [rPos, rNeg]; have : c ≠ 0 := hc.ne'; field_simp
    rw [hr, hprod, mul_div_cancel_left₀ _ hc.ne']
  set K₀ := agmPLTurnIndex α γ μ h
  have hK₀_le : (K₀ : ℝ) ≤ rPos := Nat.floor_le hrPos.le
  have hlt_K₀ : rPos < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one rPos
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_natCast]
    change c * (K₀ : ℝ) ^ 2 - 2 * α * (K₀ : ℝ) - α ^ 2 ≤ 0
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hc.le (by linarith [Nat.cast_nonneg (α := ℝ) K₀])) (sub_nonpos.2 hK₀_le)
  · intro K hK
    simp only [Set.mem_ofPred_eq] at hK
    change c * (K : ℝ) ^ 2 - 2 * α * (K : ℝ) - α ^ 2 ≤ 0 at hK
    rw [hfac] at hK
    by_contra! hgt
    have hK_real : (K₀ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (by omega : (K₀ : ℤ) + 1 ≤ K)
    have hpos1 : 0 < (K : ℝ) - rPos := by linarith
    have hpos2 : 0 < (K : ℝ) - rNeg := by linarith [Nat.cast_nonneg (α := ℝ) K₀]
    linarith [mul_pos (mul_pos hc hpos2) hpos1]

private lemma rpow_add_one_le_mul_one_add_div {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    ((t + 1 + p) / (t + p)) ^ p ≤ 1 + p / t := by
  have htp : 0 < t + p := add_pos ht hp
  have hratio_pos : 0 < (t + 1 + p) / (t + p) := div_pos (by linarith) htp
  have h1pt_pos : 0 < 1 + p / t := by positivity
  have hlog1 : Real.log ((t + 1 + p) / (t + p)) * p ≤ p / (t + p) := by
    have hle := Real.log_le_sub_one_of_pos hratio_pos
    rw [show (t + 1 + p) / (t + p) - 1 = 1 / (t + p) by field_simp; ring] at hle
    have hm := mul_le_mul_of_nonneg_right hle hp.le
    rwa [one_div_mul_eq_div] at hm
  have hlog2 : p / (t + p) ≤ Real.log (1 + p / t) := by
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 h1pt_pos)
    rw [Real.log_inv, show (1 + p / t)⁻¹ - 1 = -(p / (t + p)) by
      rw [show 1 + p / t = (t + p) / t by field_simp, inv_div]; field_simp; ring] at hle
    linarith
  rw [Real.rpow_def_of_pos hratio_pos, ← Real.exp_log h1pt_pos]
  exact Real.exp_le_exp.2 (hlog1.trans hlog2)

private lemma rpow_succ_le_rpow_mul_one_add {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (t + 1 + p) ^ p ≤ (t + p) ^ p * (1 + p / t) := by
  have htp : 0 < t + p := add_pos ht hp
  have hdiv := rpow_add_one_le_mul_one_add_div ht hp
  rw [Real.div_rpow (by linarith) htp.le, div_le_iff₀ (Real.rpow_pos_of_pos htp p)] at hdiv
  linarith

private lemma step_factor_rpow_le_sq {m : ℕ} {α : ℝ} (hm : 1 ≤ m) (hα : 0 < α) :
    (((m : ℝ) + 1 + α) / ((m : ℝ) + α)) ^ (2 * α) ≤ (1 + α / (m : ℝ)) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have hratio_pos : 0 < ((m : ℝ) + 1 + α) / ((m : ℝ) + α) :=
    div_pos (by linarith) (add_pos hm_pos hα)
  have hsq : ((((m : ℝ) + 1 + α) / ((m : ℝ) + α)) ^ α) ^ 2 ≤ (1 + α / (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hratio_pos.le α)
      (rpow_add_one_le_mul_one_add_div hm_pos hα) 2
  rwa [← Real.rpow_natCast ((((m : ℝ) + 1 + α) / ((m : ℝ) + α)) ^ α) 2,
    ← Real.rpow_mul hratio_pos.le, show α * (2 : ℕ) = 2 * α by push_cast; ring] at hsq

private lemma one_le_one_add_sq_mul_rpow {α : ℝ} (hα : 0 < α) :
    1 ≤ (1 + α) ^ 2 * ((1 + α) / (2 + α)) ^ (2 * α) := by
  have hstep := step_factor_rpow_le_sq (m := 1) le_rfl hα
  push_cast at hstep
  rw [div_one, show (1 : ℝ) + 1 + α = 2 + α by ring] at hstep
  have hpos1 : 0 < (2 + α) / (1 + α) := by positivity
  have hpos2 : 0 < (1 + α) / (2 + α) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hstep (Real.rpow_pos_of_pos hpos2 (2 * α)).le
  rwa [← Real.mul_rpow hpos1.le hpos2.le,
    show (2 + α) / (1 + α) * ((1 + α) / (2 + α)) = 1 by field_simp, Real.one_rpow] at hmul

private lemma sublinear_telescope {E : ℕ → ℝ} {α : ℝ} (hα : 0 < α) {m₀ k : ℕ} (hmk : m₀ ≤ k)
    (hstep : ∀ n : ℕ, m₀ ≤ n → n < k →
      E (n + 1) ≤ E n * ((((n : ℝ) + 1 + α) / ((n : ℝ) + 2 + α)) ^ (2 * α))) :
    E k ≤ E m₀ * ((((m₀ : ℝ) + 1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  induction d with
  | zero =>
    simp only [add_zero]
    rw [div_self (by positivity), Real.one_rpow, mul_one]
  | succ d ih =>
    have ih_d := ih (by omega) fun n hn1 hn2 ↦ hstep n hn1 (by omega)
    have hst := hstep (m₀ + d) (by omega) (by omega)
    have hposA : 0 ≤ ((m₀ : ℝ) + 1 + α) / (((m₀ + d : ℕ) : ℝ) + 1 + α) := by positivity
    have hposB : 0 ≤ (((m₀ + d : ℕ) : ℝ) + 1 + α) / (((m₀ + d : ℕ) : ℝ) + 2 + α) := by positivity
    calc E (m₀ + (d + 1)) = E (m₀ + d + 1) := by rw [Nat.add_assoc]
      _ ≤ E (m₀ + d) *
          (((((m₀ + d : ℕ) : ℝ) + 1 + α) / (((m₀ + d : ℕ) : ℝ) + 2 + α)) ^ (2 * α)) := hst
      _ ≤ (E m₀ * ((((m₀ : ℝ) + 1 + α) / (((m₀ + d : ℕ) : ℝ) + 1 + α)) ^ (2 * α))) *
          (((((m₀ + d : ℕ) : ℝ) + 1 + α) / (((m₀ + d : ℕ) : ℝ) + 2 + α)) ^ (2 * α)) :=
        mul_le_mul_of_nonneg_right ih_d (Real.rpow_nonneg hposB _)
      _ = E m₀ * ((((m₀ : ℝ) + 1 + α) / (((m₀ + (d + 1) : ℕ) : ℝ) + 1 + α)) ^ (2 * α)) := by
        rw [mul_assoc, ← Real.mul_rpow hposA hposB]
        congr 2
        have : ((m₀ + d : ℕ) : ℝ) + 1 + α ≠ 0 := by positivity
        push_cast; field_simp; ring

section HilbertPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma agmEnergy_zero_omega_one_le {γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hγ : 0 ≤ γ) (hv₁ : agmVelocity h x 1 = -h • gradient f (x 1)) :
    agmEnergy γ 0 h fStar f x y 1 ≤ γ * (f (x 1) - fStar) := by
  rw [agmEnergy_zero_omega, agmPhi_def, hv₁, neg_smul, neg_add_cancel, norm_zero, sq, mul_zero,
    mul_zero, zero_add, agmPsi_def]
  linarith [(by positivity : 0 ≤ γ * (h ^ 2 / 2 * ‖gradient f (x 1)‖ ^ 2))]

private lemma agmEnergy_zero_omega_succ_le_of_isPolyakLojasiewicz
    {L μ α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hL : 0 < L) (hα : 0 < α) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    (1 + min (2 * α / ((k : ℝ) + 1) + α ^ 2 / ((k : ℝ) + 1) ^ 2)
        (μ * h ^ 2 * (2 - γ))) *
      agmEnergy γ 0 h fStar f x y (k + 1) ≤
      agmEnergy γ 0 h fStar f x y k := by
  have hprop := agmEnergy_succ_sub_le (fStar := fStar) (ω := 0) hf_conv hsmooth hL hα hγ0.le
    hh0 hhL le_rfl zero_le_one hagm hk
  simp only [zero_mul, add_zero, sub_zero] at hprop
  rw [← agmPhi_def] at hprop
  have hc_pos : 0 < γ * h ^ 2 * (1 - γ / 2) := by
    have : 0 < 1 - γ / 2 := by linarith
    positivity
  have hgrad_lb : μ * h ^ 2 * (2 - γ) * γ * agmPsi h fStar f x (k + 1) ≤
      γ * h ^ 2 * (1 - γ / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (x (k + 1))) hc_pos.le
    have hpsi_le : agmPsi h fStar f x (k + 1) ≤ f (x (k + 1)) - fStar := by
      rw [agmPsi_def]
      linarith [mul_nonneg (div_nonneg (sq_nonneg h) zero_le_two)
        (sq_nonneg ‖gradient f (x (k + 1))‖)]
    have hc2 : 0 ≤ μ * h ^ 2 * (2 - γ) * γ := by
      have : 0 < 2 - γ := sub_pos.2 hγ2
      have hμ := hpl.pos
      positivity
    refine (mul_le_mul_of_nonneg_left hpsi_le hc2).trans ?_
    simpa [show γ * h ^ 2 * (1 - γ / 2) * (2 * μ * (f (x (k + 1)) - fStar)) =
      μ * h ^ 2 * (2 - γ) * γ * (f (x (k + 1)) - fStar) by ring] using h1
  set τ := min (2 * α / ((k : ℝ) + 1) + α ^ 2 / ((k : ℝ) + 1) ^ 2) (μ * h ^ 2 * (2 - γ))
  have hpsi_nn : 0 ≤ agmPsi h fStar f x (k + 1) :=
    (hpl.sub_nonneg (y (k + 2))).trans (sub_le_agmPsi hsmooth hL hh0.le hhL hagm (by omega))
  have hφ_coeff : (2 * α / ((k : ℝ) + 1) + α ^ 2 / ((k : ℝ) + 1) ^ 2) *
      (1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2) =
      (α / ((k : ℝ) + 1)) * (1 + (α / 2) / ((k : ℝ) + 1)) *
        ‖agmPhi h f x (k + 1)‖ ^ 2 := by
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hm_φ : τ * (1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2) ≤
      (α / ((k : ℝ) + 1)) * (1 + (α / 2) / ((k : ℝ) + 1)) * ‖agmPhi h f x (k + 1)‖ ^ 2 := by
    rw [← hφ_coeff]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hm_ψ : τ * (γ * agmPsi h fStar f x (k + 1)) ≤
      μ * h ^ 2 * (2 - γ) * γ * agmPsi h fStar f x (k + 1) := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : τ ≤ μ * h ^ 2 * (2 - γ))
      (mul_nonneg hγ0.le hpsi_nn)
    linarith
  have hE1_mul : (1 + τ) * agmEnergy γ 0 h fStar f x y (k + 1) =
      agmEnergy γ 0 h fStar f x y (k + 1) + τ * (1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2) +
        τ * (γ * agmPsi h fStar f x (k + 1)) := by
    rw [agmEnergy_zero_omega]; ring
  linarith

/-- **Two-regime suboptimality bound under convexity and the Polyak–Łojasiewicz inequality
(for any greatest quadratic turn index `K : ℤ`).** Under `ConvexOn ℝ Set.univ f`,
`TauCeti.HasLipschitzGrad L f (gradient f)` (`0 < L`),
`TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f)`, `0 < α`, `0 < γ < 2`, `0 < h ≤ 1 / √L`,
`IsAGMSeq α γ h (gradient f) x y`, and `agmVelocity h x 1 = -h • gradient f (x 1)`, if `K : ℤ` is
the greatest integer with `μ h^2 (2 - γ) K^2 - 2 α K - α^2 ≤ 0`, then for every `k ≥ 1`,
`f(y_{k + 1}) - f^* ≤ (f(x_1) - f^*) / (1 + μ h^2 (2 - γ))^{k - 1}` when `k ≤ K`, and
`f(y_{k + 1}) - f^* ≤ ((f(x_1) - f^*) / (1 + μ h^2 (2 - γ))^{K - 1})`
`  * ((K + 1 + α) / (k + 1 + α))^{2 α}` when `k > K`. -/
theorem agm_suboptimality_le_of_isGreatest {L μ α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H} {K : ℤ}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f)) (hL : 0 < L) (hα : 0 < α)
    (hγ0 : 0 < γ) (hγ2 : γ < 2) (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y) (hv₁ : agmVelocity h x 1 = -h • gradient f (x 1))
    (hK : IsGreatest
      {n : ℤ | μ * h ^ 2 * (2 - γ) * (n : ℝ) ^ 2 - 2 * α * (n : ℝ) - α ^ 2 ≤ 0} K)
    {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) - fStar ≤
      if (k : ℤ) ≤ K then
        (f (x 1) - fStar) / (1 + μ * h ^ 2 * (2 - γ)) ^ (k - 1)
      else
        (f (x 1) - fStar) / (1 + μ * h ^ 2 * (2 - γ)) ^ (K - 1) *
          (((K : ℝ) + 1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α) := by
  have hμ : 0 < μ := hpl.pos
  obtain ⟨K₀, rfl⟩ : ∃ K₀ : ℕ, K = (K₀ : ℤ) :=
    ⟨agmPLTurnIndex α γ μ h, hK.unique (isGreatest_agmPLTurnIndex hα hμ hh0 hγ2)⟩
  set c := μ * h ^ 2 * (2 - γ)
  have hc_pos : 0 < c := by dsimp only [c]; have : 0 < 2 - γ := sub_pos.2 hγ2; positivity
  have h1c_pos : 0 < 1 + c := by linarith
  set E : ℕ → ℝ := fun m ↦ agmEnergy γ 0 h fStar f x y m
  have hE_nn : ∀ m ≥ 1, 0 ≤ E m := fun m hm ↦ by
    have hle := sub_le_agmEnergy_div (fStar := fStar) (ω := 0) hsmooth hL hγ0 zero_le_one
      hh0.le hhL hagm hm
    linarith [(le_div_iff₀ hγ0).1 ((hpl.sub_nonneg (y (m + 1))).trans hle)]
  have hE1 : E 1 ≤ γ * (f (x 1) - fStar) := agmEnergy_zero_omega_one_le hγ0.le hv₁
  have hlin : ∀ m : ℕ, 1 ≤ m → m ≤ K₀ →
      E m ≤ γ * (f (x 1) - fStar) / (1 + c) ^ (m - 1) := by
    intro m hm hmK
    induction m with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hm with heq | hn1
      · have hn0 : n = 0 := by omega
        subst hn0; rw [Nat.sub_self, pow_zero, div_one]; exact hE1
      · have hn_ge1 : 1 ≤ n := by omega
        have ih_n := ih hn_ge1 (by omega)
        have hstep := agmEnergy_zero_omega_succ_le_of_isPolyakLojasiewicz hf_conv hsmooth hpl hL
          hα hγ0 hγ2 hh0 hhL hagm hn_ge1
        have hq_K : c * (K₀ : ℝ) ^ 2 - 2 * α * (K₀ : ℝ) - α ^ 2 ≤ 0 := by
          simpa only [Set.mem_ofPred_eq, Int.cast_natCast] using hK.1
        have hm_real_le : ((n : ℝ) + 1) ≤ (K₀ : ℝ) := by exact_mod_cast hmK
        have hK_pos : 0 < (K₀ : ℝ) := Nat.cast_pos.2 (by omega)
        have hq_m : c * ((n : ℝ) + 1) ^ 2 - 2 * α * ((n : ℝ) + 1) - α ^ 2 ≤ 0 := by
          set t := ((n : ℝ) + 1) / (K₀ : ℝ)
          have ht0 : 0 ≤ t := div_nonneg (by positivity) hK_pos.le
          have ht1 : t ≤ 1 := (div_le_one hK_pos).2 hm_real_le
          rw [show (n : ℝ) + 1 = t * (K₀ : ℝ) from (div_mul_cancel₀ _ hK_pos.ne').symm]
          have htsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_left ht0 ht1
          have h1 : c * (t * (K₀ : ℝ)) ^ 2 ≤ t * (c * (K₀ : ℝ) ^ 2) := by
            rw [show c * (t * (K₀ : ℝ)) ^ 2 = t ^ 2 * (c * (K₀ : ℝ) ^ 2) by ring]
            exact mul_le_mul_of_nonneg_right htsq (mul_nonneg hc_pos.le (sq_nonneg _))
          have h2 := mul_le_mul_of_nonneg_left hq_K ht0
          have h2_id : t * (c * (K₀ : ℝ) ^ 2 - 2 * α * (K₀ : ℝ) - α ^ 2) =
              t * (c * (K₀ : ℝ) ^ 2) - 2 * α * (t * (K₀ : ℝ)) - t * α ^ 2 := by ring
          have h3 : 0 ≤ (1 - t) * α ^ 2 := mul_nonneg (sub_nonneg.2 ht1) (sq_nonneg α)
          linarith
        have hc_le : c ≤ 2 * α / ((n : ℝ) + 1) + α ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          rw [← sub_nonneg, show 2 * α / ((n : ℝ) + 1) + α ^ 2 / ((n : ℝ) + 1) ^ 2 - c =
            -(c * ((n : ℝ) + 1) ^ 2 - 2 * α * ((n : ℝ) + 1) - α ^ 2) / ((n : ℝ) + 1) ^ 2 by
            have : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp; ring]
          exact div_nonneg (neg_nonneg.2 hq_m) (sq_nonneg _)
        rw [min_eq_right hc_le] at hstep
        calc E (n + 1) ≤ E n / (1 + c) := (le_div_iff₀ h1c_pos).2 (by linarith)
          _ ≤ (γ * (f (x 1) - fStar) / (1 + c) ^ (n - 1)) / (1 + c) :=
            div_le_div_of_nonneg_right ih_n h1c_pos.le
          _ = γ * (f (x 1) - fStar) / (1 + c) ^ ((n + 1) - 1) := by
            rw [div_div, ← pow_succ, Nat.sub_add_cancel hn_ge1, Nat.add_sub_cancel]
  have hsub_step : ∀ n : ℕ, 1 ≤ n → K₀ < n + 1 →
      E (n + 1) ≤ E n * ((((n : ℝ) + 1 + α) / ((n : ℝ) + 2 + α)) ^ (2 * α)) := by
    intro n hn_ge1 hn_gtK
    have hstep := agmEnergy_zero_omega_succ_le_of_isPolyakLojasiewicz hf_conv hsmooth hpl hL
      hα hγ0 hγ2 hh0 hhL hagm hn_ge1
    have hnot_mem : ¬ (c * (((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 -
        2 * α * (((n + 1 : ℕ) : ℤ) : ℝ) - α ^ 2 ≤ 0) :=
      fun hmem ↦ by have := Int.ofNat_le.1 (hK.2 hmem); omega
    push_cast at hnot_mem
    have hle_c : 2 * α / ((n : ℝ) + 1) + α ^ 2 / ((n : ℝ) + 1) ^ 2 ≤ c := by
      rw [← sub_nonneg, show c - (2 * α / ((n : ℝ) + 1) + α ^ 2 / ((n : ℝ) + 1) ^ 2) =
        (c * ((n : ℝ) + 1) ^ 2 - 2 * α * ((n : ℝ) + 1) - α ^ 2) / ((n : ℝ) + 1) ^ 2 by
        have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring]
      exact div_nonneg (not_le.1 hnot_mem).le (sq_nonneg _)
    have hsq_id : 1 + (2 * α / ((n : ℝ) + 1) + α ^ 2 / ((n : ℝ) + 1) ^ 2) =
        (1 + α / ((n : ℝ) + 1)) ^ 2 := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [min_eq_left hle_c, hsq_id] at hstep
    have hfac := step_factor_rpow_le_sq (m := n + 1) (by omega) hα
    push_cast at hfac
    have hpos1 : 0 < ((n : ℝ) + 1 + 1 + α) / ((n : ℝ) + 1 + α) := by positivity
    have hpos2 : 0 < ((n : ℝ) + 1 + α) / ((n : ℝ) + 2 + α) := by positivity
    have hbound1 : (((n : ℝ) + 1 + 1 + α) / ((n : ℝ) + 1 + α)) ^ (2 * α) * E (n + 1) ≤ E n :=
      (mul_le_mul_of_nonneg_right hfac (hE_nn (n + 1) (by omega))).trans hstep
    have hm := mul_le_mul_of_nonneg_right hbound1 (Real.rpow_pos_of_pos hpos2 (2 * α)).le
    have hrpow_inv : (((n : ℝ) + 1 + 1 + α) / ((n : ℝ) + 1 + α)) ^ (2 * α) *
        ((((n : ℝ) + 1 + α) / ((n : ℝ) + 2 + α)) ^ (2 * α)) = 1 := by
      rw [← Real.mul_rpow hpos1.le hpos2.le,
        show ((n : ℝ) + 1 + 1 + α) / ((n : ℝ) + 1 + α) *
          (((n : ℝ) + 1 + α) / ((n : ℝ) + 2 + α)) = 1 by field_simp; ring, Real.one_rpow]
    rwa [mul_right_comm, hrpow_inv, one_mul] at hm
  have hfy_le : f (y (k + 1)) - fStar ≤ E k / γ :=
    sub_le_agmEnergy_div hsmooth hL hγ0 zero_le_one hh0.le hhL hagm hk
  split_ifs with hkK
  · calc f (y (k + 1)) - fStar ≤ E k / γ := hfy_le
      _ ≤ (γ * (f (x 1) - fStar) / (1 + c) ^ (k - 1)) / γ :=
        div_le_div_of_nonneg_right (hlin k hk (Int.ofNat_le.1 hkK)) hγ0.le
      _ = (f (x 1) - fStar) / (1 + c) ^ (k - 1) := by
        rw [div_right_comm, mul_div_cancel_left₀ _ hγ0.ne']
  · have hk_gt : K₀ < k := not_le.1 fun hle ↦ hkK (Int.ofNat_le.2 hle)
    have hEk : E k ≤ γ * (f (x 1) - fStar) / (1 + c) ^ ((K₀ : ℤ) - 1) *
        ((((K₀ : ℤ) : ℝ) + 1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α) := by
      rcases Nat.eq_zero_or_pos K₀ with rfl | hKpos
      · have hnot1 : ¬ (c * ((1 : ℤ) : ℝ) ^ 2 - 2 * α * ((1 : ℤ) : ℝ) - α ^ 2 ≤ 0) :=
          fun hm ↦ by have := hK.2 hm; omega
        push_cast at hnot1
        have h1c_gt : (1 + α) ^ 2 < 1 + c := by linarith [not_le.1 hnot1]
        have hbase1 : E 1 ≤ γ * (f (x 1) - fStar) / (1 + c) ^ ((0 : ℤ) - 1) *
            ((1 + α) / (2 + α)) ^ (2 * α) := by
          rw [show (1 + c) ^ ((0 : ℤ) - 1) = (1 + c)⁻¹ by norm_num, div_inv_eq_mul]
          have h1le : 1 ≤ (1 + c) * ((1 + α) / (2 + α)) ^ (2 * α) :=
            (one_le_one_add_sq_mul_rpow hα).trans
              (mul_le_mul_of_nonneg_right h1c_gt.le (by positivity))
          calc E 1 ≤ γ * (f (x 1) - fStar) * 1 := by linarith [hE1]
            _ ≤ γ * (f (x 1) - fStar) * ((1 + c) * ((1 + α) / (2 + α)) ^ (2 * α)) :=
              mul_le_mul_of_nonneg_left h1le (mul_nonneg hγ0.le (hpl.sub_nonneg (x 1)))
            _ = _ := by ring
        have htel := sublinear_telescope (E := E) hα hk fun n hn1 _ ↦ hsub_step n hn1 (by omega)
        push_cast at htel ⊢
        rw [show (1 : ℝ) + 1 + α = 2 + α by ring] at htel
        rw [zero_add]
        have hposA : 0 ≤ (1 + α) / (2 + α) := by positivity
        have hposB : 0 ≤ (2 + α) / ((k : ℝ) + 1 + α) := by positivity
        rw [zero_sub] at hbase1
        calc E k ≤ E 1 * (((2 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α)) := htel
          _ ≤ (γ * (f (x 1) - fStar) / (1 + c) ^ (-1 : ℤ) *
                ((1 + α) / (2 + α)) ^ (2 * α)) *
              (((2 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α)) :=
            mul_le_mul_of_nonneg_right hbase1 (Real.rpow_nonneg hposB _)
          _ = γ * (f (x 1) - fStar) / (1 + c) ^ (-1 : ℤ) *
              ((1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α) := by
            rw [mul_assoc, ← Real.mul_rpow hposA hposB]
            congr 2
            have : 2 + α ≠ 0 := by positivity
            field_simp
      · have hEK₀ : E K₀ ≤ γ * (f (x 1) - fStar) / (1 + c) ^ ((K₀ : ℤ) - 1) := by
          rw [show (K₀ : ℤ) - 1 = ((K₀ - 1 : ℕ) : ℤ) by omega, zpow_natCast]
          exact hlin K₀ hKpos le_rfl
        have htel := sublinear_telescope (E := E) hα hk_gt.le fun n hn1 _ ↦
          hsub_step n (Nat.succ_le_of_lt (hKpos.trans_le hn1)) (by omega)
        rw [Int.cast_natCast]
        exact htel.trans (mul_le_mul_of_nonneg_right hEK₀ (by positivity))
    calc f (y (k + 1)) - fStar ≤ E k / γ := hfy_le
      _ ≤ (γ * (f (x 1) - fStar) / (1 + c) ^ ((K₀ : ℤ) - 1) *
            ((((K₀ : ℤ) : ℝ) + 1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α)) / γ :=
        div_le_div_of_nonneg_right hEk hγ0.le
      _ = (f (x 1) - fStar) / (1 + c) ^ ((K₀ : ℤ) - 1) *
            ((((K₀ : ℤ) : ℝ) + 1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α) := by
        rw [mul_div_right_comm, div_right_comm, mul_div_cancel_left₀ _ hγ0.ne']

/-- **Two-regime suboptimality bound under convexity and the Polyak–Łojasiewicz inequality.**
Specializes `agm_suboptimality_le_of_isGreatest` to the explicit transition index
`K = agmPLTurnIndex α γ μ h`, using integer `zpow` `^ ((agmPLTurnIndex α γ μ h : ℤ) - 1)` in the
`k > K` branch so the `K = 0` regime holds without natural-number subtraction truncation. -/
theorem agm_suboptimality_le_of_isPolyakLojasiewicz
    {L μ α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hL : 0 < L) (hα : 0 < α) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y)
    (hv₁ : agmVelocity h x 1 = -h • gradient f (x 1)) {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) - fStar ≤
      if k ≤ agmPLTurnIndex α γ μ h then
        (f (x 1) - fStar) / (1 + μ * h ^ 2 * (2 - γ)) ^ (k - 1)
      else
        (f (x 1) - fStar) /
          (1 + μ * h ^ 2 * (2 - γ)) ^ ((agmPLTurnIndex α γ μ h : ℤ) - 1) *
          (((agmPLTurnIndex α γ μ h : ℝ) + 1 + α) / ((k : ℝ) + 1 + α)) ^ (2 * α) := by
  simpa only [Int.ofNat_le, Int.cast_natCast] using
    agm_suboptimality_le_of_isGreatest hf_conv hsmooth hpl hL hα hγ0 hγ2 hh0 hhL hagm hv₁
      (isGreatest_agmPLTurnIndex hα hpl.pos hh0 hγ2) hk

/-- **Asymptotic `o(1 / k^{2 α})` sublinear convergence of `(AGM)` under convexity and the
Polyak–Łojasiewicz inequality.** For all `0 < α`, `0 < γ < 2`, and `0 < h ≤ 1 / √L`, any `(AGM)`
trajectory satisfies `(fun k ↦ f(y_{k + 1}) - f^*) =o[atTop] (fun k ↦ 1 / k^{2 α})`. -/
theorem agm_suboptimality_isLittleO_of_isPolyakLojasiewicz
    {L μ α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hL : 0 < L) (hα : 0 < α) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y) :
    (fun k : ℕ ↦ f (y (k + 1)) - fStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * α)) := by
  have hμ : 0 < μ := hpl.pos
  set E : ℕ → ℝ := fun k ↦ agmEnergy γ 0 h fStar f x y k
  have hE_nn : ∀ k ≥ 1, 0 ≤ E k := fun k hk ↦ by
    have hle := sub_le_agmEnergy_div (fStar := fStar) (ω := 0) hsmooth hL hγ0 zero_le_one
      hh0.le hhL hagm hk
    linarith [(le_div_iff₀ hγ0).1 ((hpl.sub_nonneg (y (k + 1))).trans hle)]
  set c₀ := μ * γ * h ^ 2 * (1 - γ / 2)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    have : 0 < 1 - γ / 2 := by linarith
    positivity
  set K₁ : ℕ := max 1 (Nat.ceil (4 * α / (μ * h ^ 2 * (2 - γ))))
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  set W : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 + 2 * α) ^ (2 * α) * E k
  set δ : ℕ → ℝ := fun k ↦ c₀ * ((k : ℝ) + 1 + 2 * α) ^ (2 * α) * (f (x (k + 1)) - fStar)
  have hW_nn : ∀ k ≥ 1, 0 ≤ W k := fun k hk ↦ mul_nonneg (by positivity) (hE_nn k hk)
  have hδ_nn : ∀ k : ℕ, 0 ≤ δ k := fun k ↦
    mul_nonneg (mul_nonneg hc₀_pos.le (by positivity)) (hpl.sub_nonneg (x (k + 1)))
  have hlyap : ∀ k ≥ K₁, W (k + 1) + δ k ≤ W k := by
    intro k hkK₁
    have hk1 : 1 ≤ k := hK₁_ge1.trans hkK₁
    have hprop := agmEnergy_succ_sub_le (fStar := fStar) (ω := 0) hf_conv hsmooth hL hα hγ0.le
      hh0 hhL le_rfl zero_le_one hagm hk1
    simp only [zero_mul, add_zero, sub_zero] at hprop
    rw [← agmPhi_def] at hprop
    have hdrop : (2 * α / ((k : ℝ) + 1)) * E (k + 1) -
        (2 * α * γ / ((k : ℝ) + 1)) * agmPsi h fStar f x (k + 1) ≤
        (α / ((k : ℝ) + 1)) * (1 + (α / 2) / ((k : ℝ) + 1)) *
          ‖agmPhi h f x (k + 1)‖ ^ 2 := by
      have hEk1 : E (k + 1) =
          1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2 + γ * agmPsi h fStar f x (k + 1) :=
        agmEnergy_zero_omega _ _ _ _ _ _ _
      rw [hEk1]
      have hextra : 0 ≤ (α / ((k : ℝ) + 1)) * ((α / 2) / ((k : ℝ) + 1)) *
          ‖agmPhi h f x (k + 1)‖ ^ 2 := by positivity
      have hlin_id : (2 * α / ((k : ℝ) + 1)) *
          (1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2 + γ * agmPsi h fStar f x (k + 1)) -
          (2 * α * γ / ((k : ℝ) + 1)) * agmPsi h fStar f x (k + 1) =
          (α / ((k : ℝ) + 1)) * ‖agmPhi h f x (k + 1)‖ ^ 2 := by
        have : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      linarith
    have hpsi_le : agmPsi h fStar f x (k + 1) ≤ f (x (k + 1)) - fStar := by
      rw [agmPsi_def]
      linarith [mul_nonneg (div_nonneg (sq_nonneg h) zero_le_two)
        (sq_nonneg ‖gradient f (x (k + 1))‖)]
    have hpl_step : 2 * c₀ * (f (x (k + 1)) - fStar) ≤
        γ * h ^ 2 * (1 - γ / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by
      have hc1 : 0 ≤ γ * h ^ 2 * (1 - γ / 2) := by
        have : 0 < 1 - γ / 2 := by linarith
        positivity
      have hm := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (x (k + 1))) hc1
      dsimp only [c₀]; linarith
    have hsmall : 2 * α * γ / ((k : ℝ) + 1) ≤ c₀ := by
      have h2γ : 0 < 2 - γ := sub_pos.2 hγ2
      have hden : 0 < μ * h ^ 2 * (2 - γ) := by positivity
      have hk_real : 4 * α / (μ * h ^ 2 * (2 - γ)) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hkK₁)
      rw [div_le_iff₀ (by positivity)]
      have hm := (div_le_iff₀ hden).1 hk_real
      have hmγ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1 / 2 : ℝ) * γ)
      have hc0_eq : (1 / 2 : ℝ) * γ * ((k : ℝ) * (μ * h ^ 2 * (2 - γ))) = c₀ * (k : ℝ) := by
        dsimp only [c₀]; ring
      rw [hc0_eq] at hmγ
      linarith [hc₀_pos]
    have hpsi_term : (2 * α * γ / ((k : ℝ) + 1)) * agmPsi h fStar f x (k + 1) ≤
        c₀ * (f (x (k + 1)) - fStar) :=
      (mul_le_mul_of_nonneg_left hpsi_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right hsmall (hpl.sub_nonneg (x (k + 1))))
    have hE_step : (1 + 2 * α / ((k : ℝ) + 1)) * E (k + 1) - E k +
        c₀ * (f (x (k + 1)) - fStar) ≤ 0 := by linarith
    have hw_fac : ((k : ℝ) + 2 + 2 * α) ^ (2 * α) ≤
        ((k : ℝ) + 1 + 2 * α) ^ (2 * α) * (1 + 2 * α / ((k : ℝ) + 1)) := by
      convert rpow_succ_le_rpow_mul_one_add (t := (k : ℝ) + 1) (p := 2 * α)
        (by positivity) (by positivity) using 2
      ring
    have hW1_le : W (k + 1) ≤
        ((k : ℝ) + 1 + 2 * α) ^ (2 * α) * ((1 + 2 * α / ((k : ℝ) + 1)) * E (k + 1)) := by
      dsimp only [W]; push_cast
      rw [show (k : ℝ) + 1 + 1 + 2 * α = (k : ℝ) + 2 + 2 * α by ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw_fac (hE_nn (k + 1) (by omega))
    have hmul_step := mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ ((k : ℝ) + 1 + 2 * α) ^ (2 * α)) hE_step
    dsimp only [W, δ]; linarith
  have hw_anti : Antitone (fun n : ℕ ↦ W (K₁ + n)) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [show K₁ + (n + 1) = K₁ + n + 1 by omega]
      linarith [hlyap (K₁ + n) (Nat.le_add_right K₁ n), hδ_nn (K₁ + n)]
  have hw_bdd : BddBelow (range (fun n : ℕ ↦ W (K₁ + n))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hW_nn (K₁ + n) (hK₁_ge1.trans (Nat.le_add_right K₁ n))⟩
  have hw_lim : Tendsto (fun n : ℕ ↦ W (K₁ + n)) atTop (𝓝 (⨅ n : ℕ, W (K₁ + n))) :=
    tendsto_atTop_ciInf hw_anti hw_bdd
  have hw_diff_lim : Tendsto (fun n : ℕ ↦ W (K₁ + n) - W (K₁ + n + 1)) atTop (𝓝 0) := by
    have hw_succ : Tendsto (fun n : ℕ ↦ W (K₁ + n + 1)) atTop (𝓝 (⨅ n : ℕ, W (K₁ + n))) := by
      simpa only [Nat.add_assoc] using (tendsto_add_atTop_iff_nat 1).2 hw_lim
    simpa only [sub_self] using hw_lim.sub hw_succ
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat K₁]
    simpa only [Nat.add_comm] using
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw_diff_lim
        (fun n ↦ hδ_nn (K₁ + n)) (fun n ↦ by linarith [hlyap (K₁ + n) (Nat.le_add_right K₁ n)])
  have hx_lim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1 + 2 * α) ^ (2 * α) * (f (x (m + 1)) - fStar))
      atTop (𝓝 0) := by
    have hmul := hδ_lim.const_mul c₀⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr fun m ↦ ?_
    dsimp only [δ]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
  have hy_prod_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (2 * α) * (f (y (k + 1)) - fStar))
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx_lim
      (fun m ↦ mul_nonneg (by positivity) (hpl.sub_nonneg (y (m + 2)))) fun m ↦ ?_
    have hpsi := sub_le_agmPsi (fStar := fStar) hsmooth hL hh0.le hhL hagm (k := m + 1) (by omega)
    rw [agmPsi_def] at hpsi
    have hfy_le_fx : f (y (m + 2)) - fStar ≤ f (x (m + 1)) - fStar := by
      linarith [mul_nonneg (div_nonneg (sq_nonneg h) zero_le_two)
        (sq_nonneg ‖gradient f (x (m + 1))‖)]
    have hrpow_le : (((m + 1 : ℕ) : ℝ)) ^ (2 * α) ≤ ((m : ℝ) + 1 + 2 * α) ^ (2 * α) := by
      push_cast; exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    exact mul_le_mul hrpow_le hfy_le_fx (hpl.sub_nonneg (y (m + 2))) (by positivity)
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine hy_prod_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k _
    rw [one_div, div_inv_eq_mul, mul_comm]
  · filter_upwards [eventually_ge_atTop 1] with k hk hzero
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
    exact absurd hzero (one_div_ne_zero (Real.rpow_pos_of_pos hk_pos (2 * α)).ne')

/-- **Asymptotic `o(1 / k^{2 α})` sublinear convergence of `(NAG)` under convexity and the
Polyak–Łojasiewicz inequality (`γ = 1`).** Valid for all `0 < α` and `0 < h ≤ 1 / √L`, including
the subcritical regime `0 < α ≤ 1` and the critical step parameter `h = 1 / √L`. -/
theorem nag_suboptimality_isLittleO_of_isPolyakLojasiewicz
    {L μ α h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hL : 0 < L) (hα : 0 < α) (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hnag : IsNAGSeq α (h ^ 2) (gradient f) x y) :
    (fun k : ℕ ↦ f (y (k + 1)) - fStar) =o[atTop] (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * α)) :=
  agm_suboptimality_isLittleO_of_isPolyakLojasiewicz hf_conv hsmooth hpl hL hα zero_lt_one
    one_lt_two hh0 hhL (isAGMSeq_one_iff_isNAGSeq.2 hnag)

end HilbertPL

end PolyakLojasiewicz

end Papers.arxiv_2506_21730
