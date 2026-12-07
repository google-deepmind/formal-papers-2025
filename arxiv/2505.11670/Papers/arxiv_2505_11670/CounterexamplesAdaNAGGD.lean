module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.AdaNAGLocalRates
public import Papers.arxiv_2505_11670.AdaGD
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples for Literal AdaNAG and AdaGD Source Discrepancies

Genuine-carrier Lean counterexamples on `ℝ` and `EuclideanSpace ℝ (Fin 2)` for source
discrepancies in Suh and Ma (`arXiv:2505.11670v1`):
* `adaNAGRelaxed_stepsize_lowerbound_counterexample_quadratic` (`k = 2` step-size lower bound)
* `adaNAG_main_tight_counterexample` & `adaNAGRelaxed_local_smooth_counterexample`
  (`(0.14, 2)` in `R`)
* `adaNAG_main_tight_exact_5_5_counterexample` & `adaNAGRelaxed_local_smooth_5_5_counterexample`
  (`5.5` and `22` constants in `thm:main_tight` and `thm:adanag_local_smooth`)
* `adaGD_missing_sqrt_counterexample` (missing square root in AdaGD ball radii)
* `adaGD_missing_B1_cond_counterexample` (missing `k = -1` boundary `B₁ ≤ A₀² - 1`)

All theorems are proved under standard Lean axioms.
-/

public section
noncomputable section
open Finset Metric Set
open scoped InnerProductSpace RealInnerProductSpace
namespace Papers.arxiv_2505_11670

section Helpers

private theorem hasDerivAt_and_convexOn_of_quad_sandwich {φ φ' : ℝ → ℝ} {L : ℝ}
    (hquad : ∀ x y : ℝ, 0 ≤ φ y - φ x - φ' x * (y - x) ∧
      φ y - φ x - φ' x * (y - x) ≤ (L / 2) * (y - x) ^ 2) :
    (∀ x : ℝ, HasDerivAt φ (φ' x) x) ∧ ConvexOn ℝ univ φ := by
  refine ⟨fun x ↦ hasDerivAt_iff_tendsto.mpr ?_, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hsub : Filter.Tendsto (fun y : ℝ ↦ y - x) (nhds x) (nhds (x - x)) :=
      Filter.tendsto_id.sub tendsto_const_nhds
    have hnorm : Filter.Tendsto (fun y : ℝ ↦ ‖y - x‖) (nhds x) (nhds 0) := by
      simpa using hsub.norm
    have hlim : Filter.Tendsto (fun y : ℝ ↦ (L / 2) * ‖y - x‖) (nhds x) (nhds 0) := by
      simpa using tendsto_const_nhds.mul hnorm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ by positivity) fun y ↦ ?_
    obtain ⟨h0, h1⟩ := hquad x y
    rw [smul_eq_mul, mul_comm (y - x) (φ' x), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h0]
    by_cases hyx : y = x
    · simp [hyx]
    · have hp : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hyx)
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hp.le)).trans_eq
        (by rw [← sq_abs (y - x)]; field_simp [hp.ne'])
  · set z := a * x + b * y
    have hc := add_nonneg (mul_nonneg ha (hquad z x).1) (mul_nonneg hb (hquad z y).1)
    rw [show a * (φ x - φ z - φ' z * (x - z)) + b * (φ y - φ z - φ' z * (y - z)) =
      a * φ x + b * φ y - (a + b) * φ z - φ' z * (a * x + b * y - (a + b) * z) by ring,
      hab, one_mul, one_mul, show a * x + b * y - z = 0 by dsimp [z]; ring,
      mul_zero, sub_zero] at hc
    simpa [smul_eq_mul] using hc

private theorem hasLipschitzGrad_oneD_of_sandwich {φ φ' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hquad : ∀ x y : ℝ, 0 ≤ φ y - φ x - φ' x * (y - x) ∧
      φ y - φ x - φ' x * (y - x) ≤ (L / 2) * (y - x) ^ 2)
    (hlip : ∀ x y : ℝ, ‖φ' x - φ' y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L φ φ' ∧ ConvexOn ℝ univ φ := by
  have h1 := hasDerivAt_and_convexOn_of_quad_sandwich hquad
  exact ⟨⟨hL, fun x ↦ (by apply ContinuousLinearMap.ext_ring; simp :
    ContinuousLinearMap.toSpanSingleton ℝ (φ' x) = innerSL ℝ (φ' x)) ▸
    (h1.1 x).hasFDerivAt, hlip⟩, h1.2⟩

end Helpers

section Erratum1b

/-- **Counterexample to `lemma:stepsize_lowerbound_locally_smooth` and
`lemma:stepsize_constant_lowerbound_locally_smooth` at `k = 2`**: on `f x = x ^ 2 / 2` over `ℝ`
with `x₀ = 1` and `x₀Tilde = 0` (`L₀ = 1`), for every `3 ≤ N`, `ε : ℝ`, and
`s₀ ∈ [adaNAGR0 / L₀, 0.4255 / L₀]`, relaxed AdaNAG satisfies `S₂ = 1`,
`s₂ < (adaNAGConst / α₂) * S₂`, and `s₂ < (adaNAGConst / α₂) * (1 / 1)`. -/
theorem adaNAGRelaxed_stepsize_lowerbound_counterexample_quadratic {N : ℕ} (hN : 3 ≤ N) (ε : ℝ) :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2; let g : ℝ → ℝ := id; let x₀ : ℝ := 1
    let L₀ : ℝ := initialGuessL0 g x₀ 0
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧ L₀ = 1 ∧
      ∀ s₀ ∈ Set.Icc (adaNAGR0 / L₀) (0.4255 / L₀),
        adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ 2 = 1 ∧
        adaNAGRelaxedS N ε f g x₀ s₀ 2 <
          (adaNAGConst / alphaSeq 2) * adaNAGRelaxedBigS N ε f g x₀ s₀ L₀ 2 ∧
        adaNAGRelaxedS N ε f g x₀ s₀ 2 < (adaNAGConst / alphaSeq 2) * (1 / 1) := by
  intro f g x₀ L₀
  obtain ⟨hL₀, hquad⟩ := adaNAG_stepsize_lowerbound_counterexample_quadratic
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [f, smul_eq_mul]
      rw [show (a * x + b * y) ^ 2 = (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 by
        ring, hab, one_mul]; linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]⟩,
    by simpa [f, g] using (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)),
    fun x _ ↦ by dsimp [f]; rw [zero_pow two_ne_zero, zero_div]; positivity,
    hL₀, fun s₀ hs₀ ↦ ?_⟩
  obtain ⟨hS2, hs2⟩ := hquad s₀ hs₀
  have hLeq {j : ℕ} (hj : j + 1 ≤ N) :
      adaNAGRelaxedL N ε f g x₀ s₀ j = adaNAGL f g x₀ s₀ j := by
    rw [adaNAGRelaxedL_def, adaNAGL_def, adaNAGRelaxedX_def, adaNAGX_def, adaNAGRelaxedX_def,
      adaNAGX_def, adaNAGRelaxedIter_eq_of_le ε f g x₀ s₀ (by omega),
      adaNAGRelaxedIter_eq_of_le ε f g x₀ s₀ hj]
  rw [adaNAGRelaxedBigS_succ, adaNAGRelaxedBigS_succ, adaNAGRelaxedBigS_zero, hLeq (by omega),
    hLeq (by omega), ← adaNAGBigS_zero f g x₀ s₀ L₀, ← adaNAGBigS_succ, ← adaNAGBigS_succ,
    adaNAGRelaxedS_def, adaNAGRelaxedIter_eq_of_le ε f g x₀ s₀ (by omega : 2 ≤ N), ← adaNAGS_def]
  exact ⟨hS2, hs2, by simpa [hS2] using hs2⟩

end Erratum1b

section Erratum1a

/-- Huber-type `1`-smooth function `h₁(t)` (`t^2 / 2` on `[-1, ∞)`, `-t - 1/2` on `(-∞, -1)`). -/
def huberOneD (t : ℝ) : ℝ := if -1 ≤ t then t ^ 2 / 2 else -t - 1 / 2
/-- Definitional unfolding of `huberOneD`. -/
theorem huberOneD_def (t : ℝ) : huberOneD t = if -1 ≤ t then t ^ 2 / 2 else -t - 1 / 2 := by rfl
/-- Derivative `h₁'(t) = max t (-1)` of `huberOneD`. -/
def huberOneDGrad (t : ℝ) : ℝ := if -1 ≤ t then t else -1
/-- Definitional unfolding of `huberOneDGrad`. -/
theorem huberOneDGrad_def (t : ℝ) : huberOneDGrad t = if -1 ≤ t then t else -1 := by rfl
/-- Separable `1`-smooth convex function on `EuclideanSpace ℝ (Fin 2)` refuting the literal
`(0.14, 2)` rounded energy constant in `thm:main_tight`, `thm:adanag_local_smooth`, and
`prop:adanag_local_smooth`. -/
def adaNAGQuadHuberF (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2) * (1 / 100000 : ℝ) * (u 0) ^ 2 + huberOneD (u 1)
/-- Definitional unfolding of `adaNAGQuadHuberF`. -/
theorem adaNAGQuadHuberF_def (u : EuclideanSpace ℝ (Fin 2)) :
    adaNAGQuadHuberF u = (1 / 2) * (1 / 100000 : ℝ) * (u 0) ^ 2 + huberOneD (u 1) := by rfl
/-- Gradient field of `adaNAGQuadHuberF` on `EuclideanSpace ℝ (Fin 2)`. -/
def adaNAGQuadHuberG (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 100000 : ℝ) * u 0, huberOneDGrad (u 1)]
/-- Definitional unfolding of `adaNAGQuadHuberG`. -/
theorem adaNAGQuadHuberG_def (u : EuclideanSpace ℝ (Fin 2)) :
    adaNAGQuadHuberG u = !₂[(1 / 100000 : ℝ) * u 0, huberOneDGrad (u 1)] := by rfl
/-- Initial point `x₀ = !₂[0, 1]` for the Erratum 1a counterexample. -/
def adaNAGQuadHuberX0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
/-- Definitional unfolding of `adaNAGQuadHuberX0`. -/
theorem adaNAGQuadHuberX0_def : adaNAGQuadHuberX0 = !₂[0, 1] := by rfl
/-- Initial guess point `x₀Tilde = !₂[1, 1]` for the Erratum 1a counterexample. -/
def adaNAGQuadHuberX0Tilde : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
/-- Definitional unfolding of `adaNAGQuadHuberX0Tilde`. -/
theorem adaNAGQuadHuberX0Tilde_def : adaNAGQuadHuberX0Tilde = !₂[1, 1] := by rfl

/-- Standing convexity, `1`-smoothness, minimality, and initial-value properties of
`adaNAGQuadHuberF` and `adaNAGQuadHuberG` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem adaNAGQuadHuber_properties :
    ConvexOn ℝ univ adaNAGQuadHuberF ∧
      TauCeti.HasLipschitzGrad 1 adaNAGQuadHuberF adaNAGQuadHuberG ∧
      IsMinOn adaNAGQuadHuberF univ 0 ∧ adaNAGQuadHuberF 0 = 0 ∧
      initialGuessL0 adaNAGQuadHuberG adaNAGQuadHuberX0 adaNAGQuadHuberX0Tilde = 1 / 100000 ∧
      ‖adaNAGQuadHuberX0 - 0‖ ^ 2 = 1 ∧ ‖adaNAGQuadHuberG adaNAGQuadHuberX0‖ ^ 2 = 1 := by
  have h1 := hasDerivAt_and_convexOn_of_quad_sandwich (φ := huberOneD) (φ' := huberOneDGrad)
    (L := 1) fun x y ↦ by
      rw [huberOneD_def, huberOneD_def, huberOneDGrad_def]
      split_ifs <;> constructor <;> nlinarith [sq_nonneg (y - x), sq_nonneg (y + 1)]
  have hconv : ConvexOn ℝ univ adaNAGQuadHuberF := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have h0 : (a * u 0 + b * v 0) ^ 2 ≤ a * (u 0) ^ 2 + b * (v 0) ^ 2 := by
      rw [show (a * u 0 + b * v 0) ^ 2 = (a + b) * (a * u 0 ^ 2 + b * v 0 ^ 2) -
        a * b * (u 0 - v 0) ^ 2 by ring, hab, one_mul]; nlinarith [mul_nonneg ha hb]
    have h1c := h1.2.2 (mem_univ (u 1)) (mem_univ (v 1)) ha hb hab
    simp only [adaNAGQuadHuberF_def, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply] at h1c ⊢
    nlinarith⟩
  have hfderiv (u : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt adaNAGQuadHuberF (innerSL ℝ (adaNAGQuadHuberG u)) u := by
    have hc0 := (((hasDerivAt_pow 2 (u 0)).const_mul _).congr_deriv (by ring) :
      HasDerivAt (fun t : ℝ ↦ (1 / 2) * (1 / 100000 : ℝ) * t ^ 2) ((1 / 100000 : ℝ) * u 0)
        (u 0)).comp_hasFDerivAt u (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hc1 := (h1.1 (u 1)).comp_hasFDerivAt u
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have hclm : ((1 / 100000 : ℝ) * u 0) •
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (huberOneDGrad (u 1)) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = innerSL ℝ (adaNAGQuadHuberG u) := by
      ext w; simp [adaNAGQuadHuberG_def, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    exact hclm ▸ hc0.add hc1
  have hlip (u v : EuclideanSpace ℝ (Fin 2)) :
      ‖adaNAGQuadHuberG u - adaNAGQuadHuberG v‖ ≤ 1 * ‖u - v‖ := by
    have hgl : |huberOneDGrad (u 1) - huberOneDGrad (v 1)| ≤ |u 1 - v 1| := by
      rw [huberOneDGrad_def, huberOneDGrad_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (u 1 - v 1) <;> linarith
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, adaNAGQuadHuberG_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := pow_le_pow_left₀ (abs_nonneg _) hgl 2; simp only [sq_abs] at this
    nlinarith [sq_nonneg (u 0 - v 0)]
  have hf0 : adaNAGQuadHuberF 0 = 0 := by simp [adaNAGQuadHuberF_def, huberOneD_def]
  have hnorm (v : EuclideanSpace ℝ (Fin 2)) (c : ℝ) (hc : 0 ≤ c)
      (h : v 0 ^ 2 + v 1 ^ 2 = c ^ 2) : ‖v‖ = c := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hc, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h]
  refine ⟨hconv, ⟨zero_le_one, hfderiv, hlip⟩, fun u _ ↦ by
      have : 0 ≤ huberOneD (u 1) := by rw [huberOneD_def]; split_ifs <;> [positivity; linarith]
      change adaNAGQuadHuberF 0 ≤ adaNAGQuadHuberF u; rw [hf0, adaNAGQuadHuberF_def]; positivity,
    hf0, by rw [initialGuessL0_def,
      hnorm _ (1 / 100000) (by norm_num) (by simp [adaNAGQuadHuberG_def, adaNAGQuadHuberX0_def,
        adaNAGQuadHuberX0Tilde_def, huberOneDGrad_def]),
      hnorm _ 1 zero_le_one (by simp [adaNAGQuadHuberX0_def, adaNAGQuadHuberX0Tilde_def]),
      div_one],
    by rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
       simp [adaNAGQuadHuberX0_def],
    by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
       simp [adaNAGQuadHuberG_def, adaNAGQuadHuberX0_def, huberOneDGrad_def]⟩

/-- Linear upper bound `thetaSeq m ≤ 0.505 * m + 8` for all `m : ℕ`. -/
theorem thetaSeq_le_linear (m : ℕ) : thetaSeq m ≤ 0.505 * (m : ℝ) + 8 := by
  have hlin1 (j : ℕ) : thetaSeq j ≤ 1 + (5 / 8 : ℝ) * (j : ℝ) := by
    induction j with
    | zero => simp
    | succ r ih =>
      have := one_le_thetaSeq r
      have := Real.sqrt_le_iff.mpr ⟨by positivity,
        show 1 + 4 * thetaSeq r ^ 2 ≤ (2 * thetaSeq r + 1 / 4) ^ 2 by nlinarith⟩
      rw [thetaSeq_succ]; push_cast; linarith
  by_cases hm : m ≤ 48
  · have : (m : ℝ) ≤ 48 := Nat.cast_le.mpr hm; linarith [hlin1 m]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 48 ≤ m); clear hm
    induction d with
    | zero => exact (hlin1 48).trans (by norm_num)
    | succ r ih =>
      have hj : (48 : ℝ) ≤ ((48 + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 48 ≤ 48 + r)
      have := half_add_two_le_thetaSeq (48 + r); have := (thetaSeq_pos (48 + r)).le
      have := Real.sqrt_le_iff.mpr ⟨by linarith,
        show 1 + 4 * thetaSeq (48 + r) ^ 2 ≤ (2 * thetaSeq (48 + r) + 1 / 100) ^ 2 by nlinarith⟩
      rw [← Nat.add_assoc, thetaSeq_succ]; push_cast at ih ⊢; linarith

local notation "qhF" => adaNAGQuadHuberF
local notation "qhG" => adaNAGQuadHuberG
local notation "qhX0" => adaNAGQuadHuberX0
local notation "qhS0" => (0.4255 / (1 / 100000 : ℝ) : ℝ)
local notation "err1aX" => adaNAGX qhF qhG qhX0 qhS0
local notation "err1aZ" => adaNAGZ qhF qhG qhX0 qhS0
local notation "err1aS" => adaNAGS qhF qhG qhX0 qhS0
local notation "err1aL" => adaNAGL qhF qhG qhX0 qhS0

private theorem huberOneD_of_le_neg_one {t : ℝ} (ht : t ≤ -1) : huberOneD t = -t - 1 / 2 := by
  rw [huberOneD_def]; split_ifs with h <;> [ (rw [le_antisymm ht h]; norm_num); rfl ]

private theorem qhG_of_le {u : EuclideanSpace ℝ (Fin 2)} (hu0 : u 0 = 0) (hu1 : u 1 ≤ -1) :
    qhG u = !₂[0, -1] := by
  ext i; fin_cases i <;> rw [adaNAGQuadHuberG_def]
  · rw [hu0, mul_zero]; rfl
  · change huberOneDGrad (u 1) = -1; rw [huberOneDGrad_def]; split_ifs <;> linarith

private theorem qh_coord_zero (s₀ : ℝ) (k : ℕ) :
    adaNAGX qhF qhG qhX0 s₀ k 0 = 0 ∧ adaNAGZ qhF qhG qhX0 s₀ k 0 = 0 := by
  induction k with
  | zero => simp only [adaNAGX_zero, adaNAGZ_zero, adaNAGQuadHuberX0_def]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hg0 : qhG (adaNAGX qhF qhG qhX0 s₀ m) 0 = 0 := by
      rw [adaNAGQuadHuberG_def]; change (1 / 100000 : ℝ) * _ = 0; rw [ih.1, mul_zero]
    have hz0 : adaNAGZ qhF qhG qhX0 s₀ (m + 1) 0 = 0 := by
      simp only [adaNAGZ_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ih.2, hg0,
        mul_zero, sub_zero]
    exact ⟨by simp only [adaNAGX_succ, adaNAGY_def, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, ih.1, hz0, hg0, mul_zero, sub_zero, add_zero], hz0⟩

private theorem qh_step0 :
    err1aX 1 1 < -43000 ∧ err1aZ 1 1 < -43900 ∧ err1aL 0 = 1 ∧
      err1aS 1 = adaNAGConst / alphaSeq 1 := by
  have hg0 : qhG qhX0 = !₂[0, 1] := by
    ext i; fin_cases i <;> rw [adaNAGQuadHuberG_def]
    · change (1 / 100000 : ℝ) * (0 : ℝ) = 0; ring
    · change huberOneDGrad 1 = 1; rw [huberOneDGrad_def]; norm_num
  have hg0_1 : qhG qhX0 1 = 1 := by rw [hg0]; rfl
  have hw1_lt : err1aZ 1 1 < -43900 := by
    have := thetaSeq_two_bounds; have := alphaSeq_zero_bounds
    rw [adaNAGZ_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adaNAGZ_zero, adaNAGX_zero,
      adaNAGS_zero, show qhX0 1 = 1 from rfl, hg0_1]; nlinarith
  have hv1_lt : err1aX 1 1 < -43000 := by
    have ⟨_, ht3u⟩ := thetaSeq_three_bounds
    have hy1 : adaNAGY qhF qhG qhX0 qhS0 0 1 = -42549 := by
      rw [adaNAGY_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, adaNAGX_zero, adaNAGS_zero,
        show qhX0 1 = 1 from rfl, hg0_1]; norm_num
    have := one_div_lt_one_div_of_lt (by linarith [thetaSeq_three_bounds.1]) ht3u
    rw [adaNAGX_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, hy1]; nlinarith
  have hL0 : err1aL 0 = 1 := by
    have hx1_0 := (qh_coord_zero qhS0 1).1; have hg1 := qhG_of_le hx1_0 (by linarith)
    rw [adaNAGL_def, stepLipEst_def, adaNAGX_zero,
      show ‖qhG (err1aX 1) - qhG qhX0‖ ^ 2 = 4 by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hg1, hg0]; norm_num,
      show qhF (err1aX 1) = -err1aX 1 1 - 1 / 2 by
        rw [adaNAGQuadHuberF_def, hx1_0, huberOneD_of_le_neg_one (by linarith)]; ring,
      show qhF qhX0 = 1 / 2 by
        rw [adaNAGQuadHuberF_def, adaNAGQuadHuberX0_def, huberOneD_def]; norm_num,
      show ⟪qhG (err1aX 1), qhX0 - err1aX 1⟫_ℝ = -(1 - err1aX 1 1) by
        rw [PiLp.inner_apply, Fin.sum_univ_two, hg1]; simp [adaNAGQuadHuberX0_def],
      show -err1aX 1 1 - 1 / 2 - 1 / 2 + -(1 - err1aX 1 1) = (-2 : ℝ) by ring]; norm_num
  have hS1 : adaNAGBigS qhF qhG qhX0 qhS0 (1 / 100000 : ℝ) 1 = 1 := by
    rw [adaNAGBigS_succ, adaNAGBigS_zero, hL0, adaMinInv_of_ne_zero one_ne_zero, div_one]
    norm_num
  have hlb := adaNAGS_one_ge_adaNAGConst qhF qhG qhX0 (L₀ := 1 / 100000) (by norm_num)
    (div_le_div_of_nonneg_right adaNAGR0_lt.le (by norm_num))
  rw [hS1, mul_one] at hlb
  exact ⟨hv1_lt, hw1_lt, hL0, le_antisymm
    (by rw [adaNAGS_one, hL0]; exact (adaMinInv_le_div one_ne_zero).trans_eq (div_one _)) hlb⟩

private noncomputable def err1aTerm (j : ℕ) : ℝ :=
  0.29 * (0.505 * ((j : ℝ) + 2) + 8) ^ 2 +
    (0.5 * ((j : ℝ) + 3) + 1) * (-43900 + 0.092 * (0.26 * (j : ℝ) ^ 2 + 9.3 * (j : ℝ)))

private noncomputable def err1aAntideriv (x : ℝ) : ℝ :=
  0.01196 * (x * (x - 1) / 2) ^ 2 + 0.562 * ((x - 1) * x * (2 * x - 1) / 6) -
    21945 * (x * (x - 1) / 2) - 109726 * (x - 1)

private theorem err1a_antideriv_step (j : ℕ) :
    err1aAntideriv (j + 1) - err1aAntideriv j =
      0.01196 * (j : ℝ) ^ 3 + 0.562 * (j : ℝ) ^ 2 - 21945 * (j : ℝ) - 109726 := by
  dsimp [err1aAntideriv]; ring

private theorem err1a_sum_le_antideriv {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, err1aTerm j ≤ err1aAntideriv k := by
  induction k, hk using Nat.le_induction with
  | base => simp only [Finset.Ico_self, Finset.sum_empty]; dsimp [err1aAntideriv]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]; push_cast
    have : err1aTerm m ≤ err1aAntideriv (m + 1) - err1aAntideriv m := by
      rw [err1a_antideriv_step m]; dsimp [err1aTerm]
      nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
    linarith

private theorem err1a_antideriv_le {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 1200) :
    err1aAntideriv n ≤ err1aAntideriv 2 := by
  induction n, hn2 using Nat.le_induction with
  | base => exact le_rfl
  | succ r _ ih =>
    have hrr : (r : ℝ) ≤ 1200 := by exact_mod_cast (by omega : r ≤ 1200)
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r; have := err1a_antideriv_step r; push_cast
    nlinarith [ih (by omega), show (r : ℝ) ^ 2 ≤ 1200 ^ 2 by nlinarith]

private theorem qh_traj (k : ℕ) (hk1 : 1 ≤ k) (hk1200 : k ≤ 1200) :
    err1aX k 1 ≤ -1 ∧ err1aS k = adaNAGConst / alphaSeq k ∧
      err1aZ k 1 ≤ -43900 + 0.092 * (0.26 * ((k - 1 : ℕ) : ℝ) ^ 2 + 9.3 * ((k - 1 : ℕ) : ℝ)) ∧
      thetaSeq (k + 2) ^ 2 * err1aX k 1 ≤
        (2.749 : ℝ) ^ 2 * (-43000) + ∑ j ∈ Finset.Ico 1 k, err1aTerm j := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    obtain ⟨hv1, hw1, _, hs1⟩ := qh_step0; have := thetaSeq_three_bounds.1
    refine ⟨by linarith, hs1, by simpa using hw1.le, ?_⟩
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; nlinarith
  | succ m hm ih =>
    obtain ⟨hvm, hsm, hwm, hthm⟩ := ih (by omega)
    have hgm := qhG_of_le (qh_coord_zero qhS0 m).1 hvm
    have hgm_1 : qhG (err1aX m) 1 = -1 := by rw [hgm]; rfl
    have hs_lt : err1aS m < 0.29 := by
      rw [hsm]; have ha1 := alphaSeq_one_bounds.1
      have := div_le_div_of_nonneg_left adaNAGConst_pos.le (by linarith)
        (alphaSeq_mono_of_pos le_rfl hm)
      exact this.trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith [adaNAGConst_bounds.2])
    have hth_ub2 : thetaSeq (m + 2) ≤ 0.505 * ((m : ℝ) + 2) + 8 := by
      have := thetaSeq_le_linear (m + 2); push_cast at this; linarith
    have hwm_next : err1aZ (m + 1) 1 ≤
        -43900 + 0.092 * (0.26 * (m : ℝ) ^ 2 + 9.3 * (m : ℝ)) := by
      have hz_eq : err1aZ (m + 1) 1 = err1aZ m 1 + adaNAGConst * thetaSeq (m + 2) := by
        rw [adaNAGZ_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgm_1, hsm]
        field_simp [(alphaSeq_pos m).ne']; ring
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        cases m with | zero => omega | succ n => simp
      rw [hcast] at hwm; have := adaNAGConst_bounds.2; have := (thetaSeq_pos (m + 2)).le
      have := Nat.cast_nonneg (α := ℝ) m
      have : adaNAGConst * thetaSeq (m + 2) ≤ 0.092 * (0.52 * (m : ℝ) + 9.04) := by nlinarith
      linarith [show 0.26 * ((m : ℝ) - 1) ^ 2 + 9.3 * ((m : ℝ) - 1) +
        (0.52 * (m : ℝ) + 9.04) = 0.26 * (m : ℝ) ^ 2 + 9.3 * (m : ℝ) by ring]
    have hwm_neg : err1aZ (m + 1) 1 < 0 := by
      have : (m : ℝ) ≤ 1200 := by exact_mod_cast (by omega : m ≤ 1200)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep_sum : thetaSeq (m + 3) ^ 2 * err1aX (m + 1) 1 ≤
        (2.749 : ℝ) ^ 2 * (-43000) + ∑ j ∈ Finset.Ico 1 (m + 1), err1aTerm j := by
      have hq (t a b : ℝ) (ht : t ≠ 0) :
          t ^ 2 * ((1 - 1 / t) * a + (1 / t) * b) = t * (t - 1) * a + t * b := by field_simp
      have hrec : thetaSeq (m + 3) ^ 2 * err1aX (m + 1) 1 - thetaSeq (m + 2) ^ 2 * err1aX m 1 =
          err1aS m * thetaSeq (m + 2) ^ 2 + thetaSeq (m + 3) * err1aZ (m + 1) 1 := by
        rw [adaNAGX_succ, adaNAGY_def, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hgm_1]
        rw [show (1 - 1 / thetaSeq (m + 3)) * (err1aX m 1 - err1aS m * -1) +
            1 / thetaSeq (m + 3) * err1aZ (m + 1) 1 = (1 - 1 / thetaSeq (m + 3)) *
            (err1aX m 1 + err1aS m) + (1 / thetaSeq (m + 3)) * err1aZ (m + 1) 1 by ring,
          hq _ _ _ (thetaSeq_pos _).ne', thetaSeq_mul_sub_one (m + 2)]; ring
      have ht1 : err1aS m * thetaSeq (m + 2) ^ 2 ≤ 0.29 * (0.505 * ((m : ℝ) + 2) + 8) ^ 2 := by
        have := pow_le_pow_left₀ (thetaSeq_pos _).le hth_ub2 2
        nlinarith [sq_nonneg (0.505 * ((m : ℝ) + 2) + 8)]
      have hth_lb : 0.5 * ((m : ℝ) + 3) + 1 ≤ thetaSeq (m + 3) := by
        have := half_add_two_le_thetaSeq (m + 3); push_cast at this; linarith
      have := (mul_le_mul_of_nonpos_right hth_lb hwm_neg.le).trans
        (mul_le_mul_of_nonneg_left hwm_next (by positivity : 0 ≤ 0.5 * ((m : ℝ) + 3) + 1))
      rw [Finset.sum_Ico_succ_top hm]; dsimp [err1aTerm] at *; linarith
    have hv_next : err1aX (m + 1) 1 ≤ -1 := by
      have := err1a_sum_le_antideriv (k := m + 1) (by omega)
      have := err1a_antideriv_le (by omega : 2 ≤ m + 1) hk1200
      have : err1aAntideriv 2 < -131670 := by dsimp [err1aAntideriv]; norm_num
      have hth3 := thetaSeq_le_linear (m + 3); push_cast at hth3
      have : (m : ℝ) + 3 ≤ 1202 := by exact_mod_cast (by omega : m + 3 ≤ 1202)
      have := pow_le_pow_left₀ (thetaSeq_pos (m + 3)).le
        (by linarith : thetaSeq (m + 3) ≤ 0.505 * 1202 + 8) 2
      nlinarith [sq_pos_of_pos (thetaSeq_pos (m + 3))]
    have hs_next : err1aS (m + 1) = adaNAGConst / alphaSeq (m + 1) := by
      have hLz : err1aL m = 0 := by
        rw [adaNAGL_def, stepLipEst_of_grad_eq
          (hgm.trans (qhG_of_le (qh_coord_zero qhS0 (m + 1)).1 hv_next).symm)]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [adaNAGS_succ_succ, hLz, adaMinInv_zero, hsm, Nat.succ_eq_add_one,
        show r + 1 + 1 = r + 2 from rfl, div_mul_div_comm, mul_comm (alphaSeq (r + 1)),
        mul_div_mul_right _ _ (alphaSeq_pos (r + 1)).ne']
    exact ⟨hv_next, hs_next, hwm_next, hstep_sum⟩

private theorem adaNAGState_ext {E : Type*} {st₁ st₂ : AdaNAGState E}
    (hx : st₁.x = st₂.x) (hz : st₁.z = st₂.z) (hs : st₁.s = st₂.s) : st₁ = st₂ := by
  cases st₁; cases st₂; cases hx; cases hz; cases hs; rfl

/-- For every `N : ℕ`, `ε : ℝ`, and `k ≤ 1200`, relaxed AdaNAG on `adaNAGQuadHuberF` agrees
identically with unrelaxed AdaNAG because `L_{j+1} = 0` for all `1 ≤ j < 1200`. -/
theorem adaNAGQuadHuber_relaxed_eq (N : ℕ) (ε : ℝ) {k : ℕ} (hk : k ≤ 1200) :
    adaNAGRelaxedIter N ε qhF qhG qhX0 qhS0 k = adaNAGIter qhF qhG qhX0 qhS0 k := by
  induction k with
  | zero => exact adaNAGRelaxedIter_eq_of_le ε qhF qhG qhX0 qhS0 (Nat.zero_le N)
  | succ m ih =>
    have ihm := ih (by omega)
    have hxm : adaNAGRelaxedX N ε qhF qhG qhX0 qhS0 m = err1aX m := by
      rw [adaNAGRelaxedX_def, adaNAGX_def, ihm]
    have hzm : adaNAGRelaxedZ N ε qhF qhG qhX0 qhS0 m = err1aZ m := by
      rw [adaNAGRelaxedZ_def, adaNAGZ_def, ihm]
    have hsm : adaNAGRelaxedS N ε qhF qhG qhX0 qhS0 m = err1aS m := by
      rw [adaNAGRelaxedS_def, adaNAGS_def, ihm]
    have hz1 : adaNAGRelaxedZ N ε qhF qhG qhX0 qhS0 (m + 1) = err1aZ (m + 1) := by
      rw [adaNAGRelaxedZ_succ, adaNAGZ_succ, hzm, hsm, hxm]
    have hx1 : adaNAGRelaxedX N ε qhF qhG qhX0 qhS0 (m + 1) = err1aX (m + 1) := by
      rw [adaNAGRelaxedX_succ, adaNAGX_succ, adaNAGRelaxedY_def, adaNAGY_def, hxm, hsm, hz1]
    have hL1 : adaNAGRelaxedL N ε qhF qhG qhX0 qhS0 m = err1aL m := by
      rw [adaNAGRelaxedL_def, adaNAGL_def, hxm, hx1]
    refine adaNAGState_ext
      (by rw [← adaNAGRelaxedX_def, ← adaNAGX_def, hx1])
      (by rw [← adaNAGRelaxedZ_def, ← adaNAGZ_def, hz1]) ?_
    rw [← adaNAGRelaxedS_def, ← adaNAGS_def]
    cases m with
    | zero => rw [adaNAGRelaxedS_one, adaNAGS_one, hL1]
    | succ r =>
      have hLz : err1aL (r + 1) = 0 := by
        rw [adaNAGL_def, stepLipEst_of_grad_eq ((qhG_of_le (qh_coord_zero qhS0 (r + 1)).1
          (qh_traj (r + 1) (by omega) (by omega)).1).trans (qhG_of_le
          (qh_coord_zero qhS0 (r + 2)).1 (qh_traj (r + 2) (by omega) hk).1).symm)]
      rw [adaNAGS_succ_succ, hLz, adaMinInv_zero, ← hsm]
      by_cases hlt : r + 1 < N
      · rw [adaNAGRelaxedS_succ_succ_of_lt ε _ _ _ _ hlt, hL1, hLz, adaMinInv_zero]
      · rw [adaNAGRelaxedS_succ_succ_of_ge ε _ _ _ _ (not_lt.mp hlt), hL1, hLz, adaMinInv_zero]

private theorem qh_f1200_gt :
    (5.5 * 1 / thetaSeq 1202 ^ 2) * (1399972001 : ℝ) < qhF (err1aX 1200) - qhF 0 ∧
      (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * (1399972001 : ℝ) < qhF (err1aX 1200) - qhF 0 := by
  have h1 : thetaSeq 1202 ^ 2 * err1aX 1200 1 ≤
      (2.749 : ℝ) ^ 2 * (-43000) + err1aAntideriv ((1200 : ℕ) : ℝ) :=
    (qh_traj 1200 (by omega) le_rfl).2.2.2.trans
      (add_le_add le_rfl (err1a_sum_le_antideriv (k := 1200) (by omega)))
  have h2 : (2.749 : ℝ) ^ 2 * (-43000) + err1aAntideriv ((1200 : ℕ) : ℝ) < -9406073217 := by
    dsimp [err1aAntideriv]; norm_num
  have h3 : thetaSeq 1202 ^ 2 ≤ 378237.3001 := by
    have := thetaSeq_le_linear 1202; push_cast at this
    nlinarith [thetaSeq_pos 1202, show (0.505 * 1202 + 8 : ℝ) ^ 2 = 378237.3001 by norm_num]
  have hv_lt : err1aX 1200 1 < -24800 := by
    nlinarith [h1, h2, h3, sq_pos_of_pos (thetaSeq_pos 1202)]
  have hf_val : 24799 < qhF (err1aX 1200) - qhF 0 := by
    rw [adaNAGQuadHuber_properties.2.2.2.1, sub_zero, adaNAGQuadHuberF_def,
      (qh_coord_zero qhS0 1200).1, huberOneD_of_le_neg_one (by linarith)]; linarith
  have hpoly_lt : (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * (1399972001 : ℝ) < 24799 := by norm_num
  have h4th : ((1200 : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq 1202 ^ 2 := by
    have := half_add_two_le_thetaSeq 1202; push_cast at this
    have hlb : ((1200 : ℝ) + 4) / 2 ≤ thetaSeq 1202 := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((1200 : ℝ) + 4) / 2) hlb 2]
  have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 22) (by norm_num) h4th
  rw [show (22 : ℝ) / (4 * thetaSeq 1202 ^ 2) = 5.5 * 1 / thetaSeq 1202 ^ 2 by ring,
    show (22 : ℝ) / ((1200 : ℝ) + 4) ^ 2 = 22 * 1 / ((1200 : ℝ) + 4) ^ 2 by ring] at hdiv
  exact ⟨((mul_le_mul_of_nonneg_right hdiv (by norm_num)).trans_lt hpoly_lt).trans hf_val,
    hpoly_lt.trans hf_val⟩

/-- **Counterexample to the literal `(0.14, 2)` constant in `thm:main_tight`**: on
`adaNAGQuadHuberF` over `EuclideanSpace ℝ (Fin 2)` with `x₀ = !₂[0, 1]` and `x₀Tilde = !₂[1, 1]`
(`L₀ = 1 / 100000`), `f (x 1200) - f 0` strictly exceeds `(5.5 / θ₁₂₀₂²) * R_lit` and
`(22 / (1200 + 4)²) * R_lit`. -/
theorem adaNAG_main_tight_counterexample :
    let f := adaNAGQuadHuberF; let g := adaNAGQuadHuberG
    let x₀ := adaNAGQuadHuberX0; let x₀Tilde := adaNAGQuadHuberX0Tilde
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := 0.4255 / L₀
    let R_lit := ‖x₀ - 0‖ ^ 2 + 0.14 * (1 / L₀) * (1 / L₀ - 2 / 1) * ‖g x₀‖ ^ 2
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
      L₀ = 1 / 100000 ∧ ‖x₀ - 0‖ ^ 2 = 1 ∧ ‖g x₀‖ ^ 2 = 1 ∧
      (5.5 * 1 / thetaSeq 1202 ^ 2) * R_lit < f (adaNAGX f g x₀ s₀ 1200) - f 0 ∧
      (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * R_lit < f (adaNAGX f g x₀ s₀ 1200) - f 0 := by
  intro f g x₀ x₀Tilde L₀ s₀ R_lit
  obtain ⟨hconv, hsmooth, hmin, _, hL0, hx0_sq, hg0_sq⟩ := adaNAGQuadHuber_properties
  refine ⟨hconv, hsmooth, hmin, hL0, hx0_sq, hg0_sq, ?_, ?_⟩ <;>
    · dsimp only [f, g, x₀, s₀, R_lit, L₀]; rw [hx0_sq, hg0_sq, hL0,
        show (1 : ℝ) + 0.14 * (1 / (1 / 100000)) * (1 / (1 / 100000) - 2 / 1) * 1 =
          1399972001 by norm_num]
      first | exact qh_f1200_gt.1 | exact qh_f1200_gt.2

/-- **Counterexample to the literal `(0.14, 2)` constant in `thm:adanag_local_smooth` and
`prop:adanag_local_smooth`**: for `3 ≤ N` and `0 < ε`, relaxed AdaNAG stays bounded in some
`closedBall 0 Rbar` where `g` is `1`-Lipschitz on `adaNAGLocalRegion x₀Tilde 0 Rbar`, matches
unrelaxed AdaNAG for `k ≤ 1200`, and violates both `(0.14, 2)` rate bounds at `k = 1200`. -/
theorem adaNAGRelaxed_local_smooth_counterexample {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    let f := adaNAGQuadHuberF; let g := adaNAGQuadHuberG
    let x₀ := adaNAGQuadHuberX0; let x₀Tilde := adaNAGQuadHuberX0Tilde
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := 0.4255 / L₀
    let R_lit := ‖x₀ - 0‖ ^ 2 + 0.14 * (1 / L₀) * (1 / L₀ - 2 / 1) * ‖g x₀‖ ^ 2
    ConvexOn ℝ univ f ∧ IsLocallySmooth f g ∧ IsMinOn f univ 0 ∧ L₀ = 1 / 100000 ∧
      (∃ Rbar > 0, (∀ k : ℕ, adaNAGRelaxedX N ε f g x₀ s₀ k ∈ closedBall 0 Rbar) ∧
        ∀ u ∈ adaNAGLocalRegion x₀Tilde 0 Rbar, ∀ v ∈ adaNAGLocalRegion x₀Tilde 0 Rbar,
          ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      (∀ k : ℕ, k ≤ 1200 → adaNAGRelaxedIter N ε f g x₀ s₀ k = adaNAGIter f g x₀ s₀ k) ∧
      (5.5 * 1 / thetaSeq 1202 ^ 2) * R_lit < f (adaNAGRelaxedX N ε f g x₀ s₀ 1200) - f 0 ∧
      (22 * 1 / ((1200 : ℝ) + 4) ^ 2) * R_lit < f (adaNAGRelaxedX N ε f g x₀ s₀ 1200) - f 0 := by
  intro f g x₀ x₀Tilde L₀ s₀ R_lit
  obtain ⟨hconv, hsmooth, hmin, _, hL0, hx0_sq, hg0_sq⟩ := adaNAGQuadHuber_properties
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := by dsimp only [s₀, L₀, g, x₀, x₀Tilde]; rw [hL0]; norm_num
  obtain ⟨R0, _, _, hx_ball0⟩ := adaNAGRelaxed_boundedness_locally hN hε hconv hf x₀ hmin hs₀
  have heq (k : ℕ) (hk : k ≤ 1200) :
      adaNAGRelaxedIter N ε f g x₀ s₀ k = adaNAGIter f g x₀ s₀ k := by
    dsimp only [f, g, x₀, s₀, L₀]; rw [hL0]; exact adaNAGQuadHuber_relaxed_eq N ε hk
  refine ⟨hconv, hf, hmin, hL0, ⟨max R0 1, lt_of_lt_of_le zero_lt_one (le_max_right R0 1),
    fun k ↦ closedBall_subset_closedBall (le_max_left R0 1) (hx_ball0 k),
    fun u _ v _ ↦ hsmooth.lipschitz u v⟩, heq, ?_, ?_⟩ <;>
    · rw [adaNAGRelaxedX_def, congrArg (·.x) (heq 1200 le_rfl), ← adaNAGX_def]
      dsimp only [f, g, x₀, s₀, R_lit, L₀]; rw [hx0_sq, hg0_sq, hL0,
        show (1 : ℝ) + 0.14 * (1 / (1 / 100000)) * (1 / (1 / 100000) - 2 / 1) * 1 =
          1399972001 by norm_num]
      first | exact qh_f1200_gt.1 | exact qh_f1200_gt.2

end Erratum1a

section Erratum2a

/-- Piecewise convex quadratic `f(t)` on `ℝ` with slope jump from `1` to `10^6` at `c = 3 / 200`,
refuting the missing square root in `closedBall xStar Rbar` / `closedBall xStar (3 * Rbar)`. -/
def adaGDMissingSqrtF (t : ℝ) : ℝ :=
  if t ≤ 3 / 200 then t ^ 2 / 2
  else (3 / 200) ^ 2 / 2 + (3 / 200) * (t - 3 / 200) + ((10 : ℝ) ^ 6 / 2) * (t - 3 / 200) ^ 2
/-- Definitional unfolding of `adaGDMissingSqrtF`. -/
theorem adaGDMissingSqrtF_def (t : ℝ) :
    adaGDMissingSqrtF t = if t ≤ 3 / 200 then t ^ 2 / 2
      else (3 / 200) ^ 2 / 2 + (3 / 200) * (t - 3 / 200) +
        ((10 : ℝ) ^ 6 / 2) * (t - 3 / 200) ^ 2 := by rfl
/-- Derivative `g(t)` of `adaGDMissingSqrtF`. -/
def adaGDMissingSqrtG (t : ℝ) : ℝ :=
  if t ≤ 3 / 200 then t else 3 / 200 + (10 : ℝ) ^ 6 * (t - 3 / 200)
/-- Definitional unfolding of `adaGDMissingSqrtG`. -/
theorem adaGDMissingSqrtG_def (t : ℝ) :
    adaGDMissingSqrtG t =
      if t ≤ 3 / 200 then t else 3 / 200 + (10 : ℝ) ^ 6 * (t - 3 / 200) := by rfl

/-- **Counterexample to missing square root in `thm:gd`, `cor:adagd_1/k_rate`,
`lemma:gd_lyapunov_analysis`, and `lemma:gd_stepsize_lowerbound`**: on `ℝ` with
`f = adaGDMissingSqrtF`, `A = corAdagdA 1`, `B = corAdagdB 1`, `r = 1 / 4`, `x₀ = 1 / 50`, and
`x₀Tilde = 1 / 1000`, `g` is `1`-Lipschitz on
`closedBall 0 (3 * R̄) ∪ closedBall 0 (3 * |x₀Tilde|)`, yet `x₀ ∉ closedBall 0 R̄`,
`s₁ < r / 1`, `R < 0`, and `f(x₁) - f(0)` violates the rate bounds. -/
theorem adaGD_missing_sqrt_counterexample :
    let f := adaGDMissingSqrtF; let g := adaGDMissingSqrtG
    let A := corAdagdA 1; let B := corAdagdB 1; let r : ℝ := 1 / 4
    let x₀ : ℝ := 1 / 50; let x₀Tilde : ℝ := 1 / 1000
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := r * A 0 / L₀
    let Rbar := adaGDRbar B g s₀ x₀ 0; let R := adaGDConst B g s₀ 1 x₀ 0
    AdaGDAdmissible A B r ∧ ConvexOn ℝ univ f ∧ IsLocallySmooth f g ∧ IsMinOn f univ 0 ∧
      0 < L₀ ∧ Rbar < 1 / 1000 ∧
      (∀ u ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
        ∀ v ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
          ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
      x₀ ∉ closedBall (0 : ℝ) Rbar ∧ adaGDS f g A B s₀ x₀ 1 < r / 1 ∧ R < 0 ∧
      (1 / (2 * r * A 1)) * R < f (adaGDX f g A B s₀ x₀ 1) - f 0 ∧
      (1 / (2 * ∑ i ∈ Finset.Icc 1 1, adaGDS f g A B s₀ x₀ i)) * R <
        (Finset.Icc 1 1).inf' (by simp) (fun i ↦ f (adaGDX f g A B s₀ x₀ i) - f 0) := by
  intro f g A B r x₀ x₀Tilde L₀ s₀ Rbar R
  have hAB : AdaGDAdmissible A B r :=
    (show r = corAdagdR 1 by rw [corAdagdR_def]; norm_num) ▸
      corAdagd_admissible zero_lt_one le_rfl
  obtain ⟨hsmooth, hconv⟩ := hasLipschitzGrad_oneD_of_sandwich (φ := f) (φ' := g)
    (L := (10 : ℝ) ^ 6) (by norm_num)
    (fun x y ↦ by
      dsimp [f, g]; rw [adaGDMissingSqrtF_def, adaGDMissingSqrtF_def, adaGDMissingSqrtG_def]
      split_ifs <;> constructor <;>
        nlinarith [sq_nonneg (y - x), sq_nonneg (3 / 200 - y), sq_nonneg (3 / 200 - x)])
    (fun x y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [g]
      rw [adaGDMissingSqrtG_def, adaGDMissingSqrtG_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (x - y) <;> linarith)
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hmin : IsMinOn f univ 0 := fun t _ ↦ by
    rw [show f 0 = 0 by dsimp [f]; rw [adaGDMissingSqrtF_def]; norm_num]
    dsimp [f]; rw [adaGDMissingSqrtF_def]; split_ifs <;> nlinarith
  have hgx0 : g x₀ = 1000003 / 200 := by dsimp [g, x₀]; rw [adaGDMissingSqrtG_def]; norm_num
  have hL0 : L₀ = 5000014 / 19 := by
    dsimp [L₀]; rw [initialGuessL0_def, hgx0,
      show g x₀Tilde = 1 / 1000 by dsimp [g, x₀Tilde]; rw [adaGDMissingSqrtG_def]; norm_num]
    simp only [x₀, x₀Tilde, Real.norm_eq_abs]; norm_num
  have hA0 : A 0 = 3 := by dsimp [A]; rw [corAdagdA_def]; norm_num
  have hs0 : s₀ = 57 / 20000056 := by dsimp [s₀]; rw [hA0, hL0]; norm_num
  have hRbar : Rbar < 1 / 1000 := by
    dsimp [Rbar]; rw [adaGDRbar_def, show B 0 = 1 by dsimp [B]; rw [corAdagdB_def]; norm_num,
      hs0, hgx0]; simp only [x₀, sub_zero, Real.norm_eq_abs]; norm_num
  have hlip : ∀ u ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
      ∀ v ∈ closedBall (0 : ℝ) (3 * Rbar) ∪ closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖),
        ‖g u - g v‖ ≤ 1 * ‖u - v‖ := by
    have hm {z : ℝ} (hz : z ∈ closedBall (0 : ℝ) (3 * Rbar) ∪
        closedBall (0 : ℝ) (3 * ‖x₀Tilde - 0‖)) : z ≤ 3 / 200 := by
      rcases hz with h1 | h1 <;> rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
      · linarith [(abs_le.mp h1).2]
      · rw [show ‖x₀Tilde - 0‖ = 1 / 1000 by simp [x₀Tilde]] at h1; linarith [(abs_le.mp h1).2]
    intro u hu v hv; dsimp only [g]
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, adaGDMissingSqrtG_def, adaGDMissingSqrtG_def,
      ite_eq_left_iff.mpr fun h ↦ absurd (hm hu) h, ite_eq_left_iff.mpr fun h ↦ absurd (hm hv) h]
  have hR_neg : R < 0 := by
    have : 1 < (s₀ / 1) * ‖g x₀‖ ^ 2 := by rw [hs0, hgx0, Real.norm_eq_abs]; norm_num
    dsimp [R]; rw [adaGDConst_def]; linarith
  have := adaGDS_pos hconv hsmooth.hasFDerivAt hAB.A_pos hAB.B_pos
    (s₀ := s₀) (by rw [hs0]; norm_num) x₀ 1
  have := hAB.A_pos 1
  have : 0 ≤ f (adaGDX f g A B s₀ x₀ 1) - f 0 := sub_nonneg.mpr (hmin (mem_univ _))
  refine ⟨hAB, hconv, hf, hmin, by rw [hL0]; norm_num, hRbar, hlip,
    by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le,
      show |(x₀ : ℝ)| = 1 / 50 by simp [x₀, abs_of_pos]]; linarith,
    by have h1 := adaGDS_succ_le_mul f g A B s₀ x₀ 0
       rw [adaGDS_zero, adaGDRatioS_zero, hA0] at h1; rw [hs0] at h1 ⊢; dsimp only [r]; linarith,
    hR_neg, by linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 / (2 * r * A 1)) hR_neg],
    by simp only [Finset.Icc_self, Finset.sum_singleton, Finset.inf'_singleton]
       linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 / (2 * adaGDS f g A B s₀ x₀ 1))
         hR_neg]⟩

end Erratum2a

section Erratum2b

/-- Parameter sequence `A_k = k + 3` for the Erratum 2b counterexample. -/
def adaGDMissingB1A (k : ℕ) : ℝ := (k : ℝ) + 3
/-- Definitional unfolding of `adaGDMissingB1A`. -/
theorem adaGDMissingB1A_def (k : ℕ) : adaGDMissingB1A k = (k : ℝ) + 3 := by rfl
/-- Parameter sequence `B : ℕ → ℝ` (`0 ↦ 1`, `1 ↦ 100`, `k + 2 ↦ k + 3`). -/
def adaGDMissingB1B : ℕ → ℝ | 0 => 1 | 1 => 100 | k + 2 => (k : ℝ) + 3
/-- Value `adaGDMissingB1B 0 = 1`. -/
@[simp] theorem adaGDMissingB1B_zero : adaGDMissingB1B 0 = 1 := by rfl
/-- Value `adaGDMissingB1B 1 = 100`. -/
@[simp] theorem adaGDMissingB1B_one : adaGDMissingB1B 1 = 100 := by rfl
/-- Value `adaGDMissingB1B (k + 2) = k + 3`. -/
@[simp] theorem adaGDMissingB1B_succ_succ (k : ℕ) : adaGDMissingB1B (k + 2) = (k : ℝ) + 3 := by rfl
/-- Definitional unfolding of `adaGDMissingB1B`. -/
theorem adaGDMissingB1B_def (k : ℕ) :
    adaGDMissingB1B k = match k with | 0 => 1 | 1 => 100 | m + 2 => (m : ℝ) + 3 := by
  cases k with | zero => rfl | succ m => cases m <;> rfl
/-- `1`-smooth convex Huber function on `ℝ` (`t^2 / 2` for `t ≤ 1`, `t - 1/2` for `t > 1`). -/
def adaGDMissingB1F (t : ℝ) : ℝ := if t ≤ 1 then t ^ 2 / 2 else t - 1 / 2
/-- Definitional unfolding of `adaGDMissingB1F`. -/
theorem adaGDMissingB1F_def (t : ℝ) :
    adaGDMissingB1F t = if t ≤ 1 then t ^ 2 / 2 else t - 1 / 2 := by rfl
/-- Derivative `g(t) = min t 1` of `adaGDMissingB1F`. -/
def adaGDMissingB1G (t : ℝ) : ℝ := if t ≤ 1 then t else 1
/-- Definitional unfolding of `adaGDMissingB1G`. -/
theorem adaGDMissingB1G_def (t : ℝ) : adaGDMissingB1G t = if t ≤ 1 then t else 1 := by rfl

/-- **Counterexample to omitting the `k = -1` case `B₁ ≤ A₀² - 1` of `ineq:gd_A_B_relation`**:
with `A = adaGDMissingB1A`, `B = adaGDMissingB1B`, and `r = 3 / 110`, all literal conditions of
`5_adagd.tex:45-54` hold while `B 1 ≤ A 0 ^ 2 - 1` fails, and on `adaGDMissingB1F` with
`x₀ = 3 / 2`, `x₀Tilde = 0` (`L₀ = 2 / 3`, `s₀ = 27 / 220`), we have `V₀ < V₁`. -/
theorem adaGD_missing_B1_cond_counterexample :
    let A := adaGDMissingB1A; let B := adaGDMissingB1B; let r : ℝ := 3 / 110
    let f := adaGDMissingB1F; let g := adaGDMissingB1G
    let x₀ : ℝ := 3 / 2; let x₀Tilde : ℝ := 0
    let L₀ := initialGuessL0 g x₀ x₀Tilde; let s₀ := r * A 0 / L₀
    (∀ k : ℕ, 0 < A k ∧ 0 < B k) ∧ 0 < r ∧ r ≤ 1 ∧
      (∀ k : ℕ, 1 ≤ (A k + 1) / A (k + 1)) ∧ (∀ k : ℕ, r ≤ adaGDRatioL A B k) ∧
      (∀ k : ℕ, B (k + 2) ≤ A (k + 1) ^ 2 / (A k + 1) - 1) ∧ ¬ (B 1 ≤ A 0 ^ 2 - 1) ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ 0 ∧
      L₀ = 2 / 3 ∧ s₀ = 27 / 220 ∧ adaGDV f g A B s₀ x₀ 0 0 < adaGDV f g A B s₀ x₀ 0 1 := by
  intro A B r f g x₀ x₀Tilde L₀ s₀
  have hA_pos (k : ℕ) : 0 < A k := by dsimp [A]; rw [adaGDMissingB1A_def]; positivity
  have hB_pos (k : ℕ) : 0 < B k := by
    dsimp [B]; rcases k with _ | _ | n <;>
      [norm_num; norm_num; (rw [adaGDMissingB1B_succ_succ]; positivity)]
  have hratioL (k : ℕ) : r ≤ adaGDRatioL A B k := by
    rw [adaGDRatioL_def, show r = ((110 : ℝ) / 3)⁻¹ by norm_num]
    refine inv_anti₀ (add_pos (div_pos (hA_pos k) (hB_pos k))
      (div_pos (by linarith [hB_pos (k + 1)]) (hA_pos k))) ?_
    rcases k with _ | _ | n <;> [skip; skip; (
      have hid : A (n + 2) / B (n + 2) + (B (n + 3) + 1) / A (n + 2) =
          ((n : ℝ) + 5) / ((n : ℝ) + 3) + 1 := by
        dsimp [A, B]; simp only [adaGDMissingB1A_def, adaGDMissingB1B_succ_succ]; push_cast
        field_simp [show (n : ℝ) + 5 ≠ 0 by positivity]; ring
      rw [hid, add_comm, ← le_sub_iff_add_le', div_le_iff₀ (by positivity : 0 < (n : ℝ) + 3)]
      nlinarith)]
    all_goals dsimp [A, B]; simp [adaGDMissingB1A_def]; norm_num
  obtain ⟨hsmooth, hconv⟩ := hasLipschitzGrad_oneD_of_sandwich (φ := f) (φ' := g) (L := 1)
    zero_le_one (fun x y ↦ by
      dsimp [f, g]; rw [adaGDMissingB1F_def, adaGDMissingB1F_def, adaGDMissingB1G_def]
      split_ifs <;> constructor <;> nlinarith [sq_nonneg (y - x), sq_nonneg (y - 1)])
    (fun x y ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [g]
      rw [adaGDMissingB1G_def, adaGDMissingB1G_def]
      split_ifs <;> rw [abs_le] <;> constructor <;> cases abs_cases (x - y) <;> linarith)
  have hf0 : f 0 = 0 := by dsimp [f]; rw [adaGDMissingB1F_def]; norm_num
  have hgx0 : g x₀ = 1 := by dsimp [g, x₀]; rw [adaGDMissingB1G_def]; norm_num
  have hL0 : L₀ = 2 / 3 := by
    dsimp [L₀]; rw [initialGuessL0_def, hgx0,
      show g x₀Tilde = 0 by dsimp [g, x₀Tilde]; rw [adaGDMissingB1G_def]; norm_num]
    simp [x₀, x₀Tilde]
  have hs0 : s₀ = 27 / 220 := by
    dsimp [s₀, A]; rw [hL0, adaGDMissingB1A_def]; norm_num
  have hx1 : adaGDX f g A B s₀ x₀ 1 = 303 / 220 := by
    rw [adaGDX_succ, adaGDX_zero, adaGDS_zero, hs0, hgx0]; norm_num
  have hgx1 : g (303 / 220) = 1 := by dsimp [g]; rw [adaGDMissingB1G_def]; norm_num
  have hs1 : adaGDS f g A B s₀ x₀ 1 = 9 / 220 := by
    rw [adaGDS_succ, adaGDS_zero, adaGDRatioS_zero, adaGDLStep_def, adaGDX_zero, hx1,
      stepLipEst_of_grad_eq (hgx0.trans hgx1.symm), adaMinInv_zero, hs0]
    dsimp [A]; rw [adaGDMissingB1A_def]; norm_num
  have hx2 : adaGDX f g A B s₀ x₀ 2 = 294 / 220 := by rw [adaGDX_succ, hx1, hs1, hgx1]; norm_num
  have hs2 : adaGDS f g A B s₀ x₀ 2 = 9 / 220 := by
    rw [adaGDS_succ, adaGDRatioS_succ, hs1, adaGDLStep_def, hx1, hx2,
      stepLipEst_of_grad_eq (hgx1.trans (show g (294 / 220) = 1 by
        dsimp [g]; rw [adaGDMissingB1G_def]; norm_num).symm), adaMinInv_zero]
    dsimp [A]; simp [adaGDMissingB1A_def]; norm_num
  refine ⟨fun k ↦ ⟨hA_pos k, hB_pos k⟩, by norm_num, by norm_num, fun k ↦ by
      rw [one_le_div (hA_pos (k + 1))]; dsimp [A]; rw [adaGDMissingB1A_def, adaGDMissingB1A_def]
      push_cast; linarith,
    hratioL, fun k ↦ by
      dsimp [A, B]; simp only [adaGDMissingB1A_def, adaGDMissingB1B_succ_succ]; push_cast
      field_simp [show (k : ℝ) + 4 ≠ 0 by positivity]; ring_nf; exact le_rfl,
    by dsimp [A, B]; simp [adaGDMissingB1A_def]; norm_num, hconv, hsmooth, fun t _ ↦ by
      rw [hf0]; dsimp [f]; rw [adaGDMissingB1F_def]; split_ifs <;> [positivity; linarith],
    hL0, hs0, ?_⟩
  rw [adaGDV_def, adaGDV_def, adaGDX_zero, adaGDS_zero, Nat.zero_add, hx1, hx2, hs1, hs2, hs0,
    hf0, hgx0, hgx1, show f x₀ = 1 by dsimp [f, x₀]; rw [adaGDMissingB1F_def]; norm_num,
    show f (303 / 220) = 193 / 220 by dsimp [f]; rw [adaGDMissingB1F_def]; norm_num]
  dsimp [A, B]; simp [adaGDMissingB1A_def]; norm_num

end Erratum2b

section LiteralMainTightConstants

private def mtPhi (d x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ d then x ^ 2 / 2 else d * x - d ^ 2 / 2

private def mtPhiG (d x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ d then x else d

private def mtPsi (x : ℝ) : ℝ := if x ≤ 1 then 0 else (x - 1) ^ 2 / 2

private def mtPsiG (x : ℝ) : ℝ := if x ≤ 1 then 0 else x - 1

private def mtFun (d x : ℝ) : ℝ := mtPhi d x + mtPsi x

private def mtGrad (d x : ℝ) : ℝ := mtPhiG d x + mtPsiG x

private theorem mtPhi_sandwich {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    0 ≤ mtPhi d y - mtPhi d x - mtPhiG d x * (y - x) ∧
      mtPhi d y - mtPhi d x - mtPhiG d x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  dsimp [mtPhi, mtPhiG]
  split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg y, sq_nonneg (y - d), sq_nonneg (x - d)]

private theorem mtPsi_sandwich (x y : ℝ) :
    0 ≤ mtPsi y - mtPsi x - mtPsiG x * (y - x) ∧
      mtPsi y - mtPsi x - mtPsiG x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  dsimp [mtPsi, mtPsiG]; split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - 1), sq_nonneg (x - 1)]

private theorem mtFun_props {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ConvexOn ℝ univ (mtFun d) ∧ TauCeti.HasLipschitzGrad 1 (mtFun d) (mtGrad d) ∧
      IsMinOn (mtFun d) univ 0 := by
  have h1 := hasDerivAt_and_convexOn_of_quad_sandwich (φ := mtFun d) (φ' := mtGrad d) (L := 2)
    fun x y ↦ by
      obtain ⟨ha1, ha2⟩ := mtPhi_sandwich hd x y; obtain ⟨hb1, hb2⟩ := mtPsi_sandwich x y
      dsimp [mtFun, mtGrad]; constructor <;> linarith
  have hmon : ∀ u v : ℝ, u ≤ v →
      0 ≤ mtGrad d v - mtGrad d u ∧ mtGrad d v - mtGrad d u ≤ v - u := by
    intro u v huv; dsimp [mtGrad, mtPhiG, mtPsiG]
    split_ifs <;> constructor <;> linarith
  have hlip : ∀ x y : ℝ, ‖mtGrad d x - mtGrad d y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total x y with hxy | hyx
    · obtain ⟨h0, h1m⟩ := hmon x y hxy
      rw [abs_sub_comm (mtGrad d x), abs_of_nonneg h0, abs_sub_comm x y,
        abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h1m
    · obtain ⟨h0, h1m⟩ := hmon y x hyx
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h1m
  have hmin : IsMinOn (mtFun d) univ 0 := fun x _ ↦ by
    have h0 : mtFun d 0 = 0 := by simp [mtFun, mtPhi, mtPsi]
    have hnn : 0 ≤ mtFun d x := by dsimp [mtFun, mtPhi, mtPsi]; split_ifs <;> nlinarith
    simpa [h0] using hnn
  refine ⟨h1.2, TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_, hlip⟩, hmin⟩
  have hclm : innerSL ℝ (mtGrad d x) = ContinuousLinearMap.toSpanSingleton ℝ (mtGrad d x) := by
    apply ContinuousLinearMap.ext_ring; simp
  exact hclm ▸ (h1.1 x).hasFDerivAt

private theorem mtStepLip_ge_one {d a b : ℝ} (hd1 : d ≤ 1) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a ≠ b) :
    stepLipEst (mtFun d) (mtGrad d) a b = 1 := by
  have hd0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hga : mtGrad d a = d + (a - 1) := by dsimp [mtGrad, mtPhiG, mtPsiG]; split_ifs <;> linarith
  have hgb : mtGrad d b = d + (b - 1) := by dsimp [mtGrad, mtPhiG, mtPsiG]; split_ifs <;> linarith
  have hfa : mtFun d a = d * a - d ^ 2 / 2 + (a - 1) ^ 2 / 2 := by
    dsimp [mtFun, mtPhi, mtPsi]; split_ifs <;> nlinarith
  have hfb : mtFun d b = d * b - d ^ 2 / 2 + (b - 1) ^ 2 / 2 := by
    dsimp [mtFun, mtPhi, mtPsi]; split_ifs <;> nlinarith
  rw [stepLipEst_def, hga, hgb, hfa, hfb, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
    sq_abs]
  have hden : (d * b - d ^ 2 / 2 + (b - 1) ^ 2 / 2) - (d * a - d ^ 2 / 2 + (a - 1) ^ 2 / 2) +
      (a - b) * (d + (b - 1)) = -(a - b) ^ 2 / 2 := by ring
  have hnum : -((d + (b - 1) - (d + (a - 1))) ^ 2 / 2) = -(a - b) ^ 2 / 2 := by ring
  have hne0 : -(a - b) ^ 2 / 2 ≠ 0 := by
    rw [neg_div]; exact neg_ne_zero.mpr (by have := sub_ne_zero.mpr hab; positivity)
  rw [hden, hnum]; exact div_self hne0

private theorem mtGrad_bounds {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ≤ 1) :
    0 ≤ mtGrad d x ∧ mtGrad d x ≤ d := by
  dsimp [mtGrad, mtPhiG, mtPsiG]; split_ifs <;> constructor <;> linarith

private theorem mtFun_ge_linear {d x : ℝ} (hd : 0 < d) (hdx : d ≤ x) :
    d * x - d ^ 2 / 2 ≤ mtFun d x := by
  dsimp [mtFun, mtPhi, mtPsi]; split_ifs <;> nlinarith

private theorem thetaSeq_six_bounds : (4.365 : ℝ) < thetaSeq 6 ∧ thetaSeq 6 < 4.3652 := by
  obtain ⟨ht5l, ht5u⟩ := thetaSeq_five_bounds
  have hl : (7.73 : ℝ) < Real.sqrt (1 + 4 * thetaSeq 5 ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by nlinarith)
  have hu : Real.sqrt (1 + 4 * thetaSeq 5 ^ 2) < (7.7304 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  rw [thetaSeq_succ]; constructor <;> linarith

private theorem thetaSeq_le_linear_tight (m : ℕ) :
    thetaSeq m ≤ 0.506 * (m : ℝ) + 2.1 := by
  have h4 : ∀ r : ℕ, thetaSeq (4 + r) ≤ 0.54 * ((4 + r : ℕ) : ℝ) + 1.2 := by
    intro r; induction r with
    | zero => simpa using thetaSeq_four_bounds.2.le.trans (by norm_num)
    | succ r ih =>
      rw [← Nat.add_assoc, thetaSeq_succ]
      have hsq : 1 + 4 * thetaSeq (4 + r) ^ 2 ≤
          (1.08 * ((4 + r : ℕ) : ℝ) + 2.48) ^ 2 := by
        have := (thetaSeq_pos (4 + r)).le
        have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
        push_cast at ih ⊢; nlinarith
      have hrt := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hcast : ((4 + r + 1 : ℕ) : ℝ) = ((4 + r : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
  have h16 : ∀ r : ℕ, thetaSeq (16 + r) ≤ 0.515 * ((16 + r : ℕ) : ℝ) + 1.65 := by
    intro r; induction r with
    | zero =>
      have h12 := h4 12
      rw [show (4 + 12 : ℕ) = 16 by omega] at h12
      push_cast at h12 ⊢; exact h12.trans (by norm_num)
    | succ r ih =>
      rw [← Nat.add_assoc, thetaSeq_succ]
      have hsq : 1 + 4 * thetaSeq (16 + r) ^ 2 ≤
          (1.03 * ((16 + r : ℕ) : ℝ) + 3.33) ^ 2 := by
        have := (thetaSeq_pos (16 + r)).le
        have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
        push_cast at ih ⊢; nlinarith
      have hrt := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hcast : ((16 + r + 1 : ℕ) : ℝ) = ((16 + r : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
  have h40 : ∀ r : ℕ, thetaSeq (40 + r) ≤ 0.506 * ((40 + r : ℕ) : ℝ) + 2.1 := by
    intro r; induction r with
    | zero =>
      have h24 := h16 24
      rw [show (16 + 24 : ℕ) = 40 by omega] at h24
      push_cast at h24 ⊢; exact h24.trans (by norm_num)
    | succ r ih =>
      rw [← Nat.add_assoc, thetaSeq_succ]
      have hsq : 1 + 4 * thetaSeq (40 + r) ^ 2 ≤
          (1.012 * ((40 + r : ℕ) : ℝ) + 4.212) ^ 2 := by
        have := (thetaSeq_pos (40 + r)).le
        have := (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
        push_cast at ih ⊢; nlinarith
      have hrt := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hcast : ((40 + r + 1 : ℕ) : ℝ) = ((40 + r : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; linarith
  rcases m with _ | _ | _ | _ | k
  · simp; norm_num
  · linarith [thetaSeq_one_bounds.2]
  · push_cast; linarith [thetaSeq_two_bounds.2]
  · push_cast; linarith [thetaSeq_three_bounds.2]
  · by_cases hk16 : k + 4 < 16
    · have hk_le : ((k + 4 : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : k + 4 ≤ 15)
      have := h4 k; rw [show 4 + k = k + 4 by omega] at this
      rw [show k + 1 + 1 + 1 + 1 = k + 4 by omega]; linarith
    · by_cases hk40 : k + 4 < 40
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : 16 ≤ k + 4)
        have hk_le : ((16 + r : ℕ) : ℝ) ≤ 39 := by exact_mod_cast (by omega : 16 + r ≤ 39)
        have := h16 r
        rw [show k + 1 + 1 + 1 + 1 = 16 + r by omega]; linarith
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (by omega : 40 ≤ k + 4)
        have := h40 r
        rwa [show k + 1 + 1 + 1 + 1 = 40 + r by omega]

private theorem conv_comb_mem_Ioo {w y z a b : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hya : a < y) (hyb : y < b) (hza : a < z) (hzb : z < b) :
    a < (1 - w) * y + w * z ∧ (1 - w) * y + w * z < b := by
  constructor <;> nlinarith

private theorem mt_init_and_steps :
    let d : ℝ := 1 / 500
    let f := mtFun d; let g := mtGrad d
    let x₀ : ℝ := 1 + 2 * d; let x₀Tilde : ℝ := 1; let s₀ : ℝ := 0.4255
    initialGuessL0 g x₀ x₀Tilde = 1 ∧
      adaNAGS f g x₀ s₀ 1 = adaNAGConst / alphaSeq 1 ∧
      adaNAGS f g x₀ s₀ 2 = adaNAGConstTight / alphaSeq 2 ∧
      (0.996 : ℝ) ≤ adaNAGX f g x₀ s₀ 4 ∧ adaNAGX f g x₀ s₀ 4 ≤ 1 ∧
      (0.996 : ℝ) ≤ adaNAGZ f g x₀ s₀ 4 ∧ adaNAGZ f g x₀ s₀ 4 ≤ 1 := by
  intro d f g x₀ x₀Tilde s₀
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, _⟩ := mtFun_props hd hd1
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := by norm_num [s₀]
  have hg_ge1 : ∀ x : ℝ, 1 ≤ x → g x = d + (x - 1) := fun x hx ↦ by
    dsimp [g, mtGrad, mtPhiG, mtPsiG, d] at *; split_ifs <;> linarith
  have hL₀ : initialGuessL0 g x₀ x₀Tilde = 1 := by
    rw [initialGuessL0_def, hg_ge1 x₀ (by norm_num [x₀, d]), hg_ge1 x₀Tilde le_rfl]
    dsimp [x₀, x₀Tilde, d]; norm_num
  obtain ⟨ht2l, ht2u⟩ := thetaSeq_two_bounds
  obtain ⟨ht3l, ht3u⟩ := thetaSeq_three_bounds
  obtain ⟨ht4l, ht4u⟩ := thetaSeq_four_bounds
  obtain ⟨ht5l, ht5u⟩ := thetaSeq_five_bounds
  obtain ⟨ha0l, ha0u⟩ := alphaSeq_zero_bounds
  obtain ⟨ha1l, ha1u⟩ := alphaSeq_one_bounds
  obtain ⟨ha2l, ha2u⟩ := alphaSeq_two_bounds
  obtain ⟨ha3l, ha3u⟩ := alphaSeq_three_bounds
  obtain ⟨hCl, hCu⟩ := adaNAGConst_bounds
  obtain ⟨hC1l, hC1u⟩ := adaNAGConstTight_bounds
  have hg0 : g x₀ = 0.006 := by rw [hg_ge1 x₀ (by norm_num [x₀, d])]; norm_num [x₀, d]
  have hz1_bd : (1.001363 : ℝ) < adaNAGZ f g x₀ s₀ 1 ∧ adaNAGZ f g x₀ s₀ 1 < 1.001364 := by
    rw [adaNAGZ_succ, adaNAGZ_zero, adaNAGX_zero, adaNAGS_zero, smul_eq_mul, hg0]
    dsimp [x₀, s₀, d]; constructor <;> nlinarith only [ht2l, ht2u, ha0l, ha0u]
  have hy1_eq : adaNAGY f g x₀ s₀ 0 = 1.001447 := by
    rw [adaNAGY_def, adaNAGX_zero, adaNAGS_zero, smul_eq_mul, hg0]; norm_num [x₀, s₀, d]
  have hw3_pos : 0 < 1 / thetaSeq 3 := one_div_pos.mpr (thetaSeq_pos 3)
  have hw3_lt : 1 / thetaSeq 3 < 1 :=
    (div_lt_one (thetaSeq_pos 3)).mpr (one_lt_thetaSeq_of_pos (by omega))
  have hx1_bd : (1.001363 : ℝ) < adaNAGX f g x₀ s₀ 1 ∧ adaNAGX f g x₀ s₀ 1 < 1.001448 := by
    rw [adaNAGX_succ, show (0 : ℕ) + 1 = 1 by rfl, smul_eq_mul, smul_eq_mul, hy1_eq]
    exact conv_comb_mem_Ioo hw3_pos hw3_lt (by norm_num) (by norm_num) hz1_bd.1
      (hz1_bd.2.trans (by norm_num))
  have hx1_ge1 : 1 ≤ adaNAGX f g x₀ s₀ 1 :=
    (by norm_num : (1 : ℝ) ≤ 1.001363).trans hx1_bd.1.le
  have hL0_step : adaNAGL f g x₀ s₀ 0 = 1 := by
    rw [adaNAGL_def, adaNAGX_zero, show (0 : ℕ) + 1 = 1 by rfl]
    refine mtStepLip_ge_one hd1 (by norm_num [x₀, d]) hx1_ge1 ?_
    exact ne_of_gt (hx1_bd.2.trans (by norm_num [x₀, d]))
  have hS1 : adaNAGBigS f g x₀ s₀ 1 1 = 1 := by
    rw [adaNAGBigS_succ, adaNAGBigS_zero, hL0_step, adaMinInv_of_ne_zero one_ne_zero, div_one]
    norm_num
  have hs1_eq : adaNAGS f g x₀ s₀ 1 = adaNAGConst / alphaSeq 1 := by
    have hlb := adaNAGS_one_ge_adaNAGConst f g x₀ (s₀ := s₀) one_pos
      (by rw [div_one]; exact adaNAGR0_lt.le)
    rw [hS1, mul_one] at hlb
    exact le_antisymm
      (by rw [adaNAGS_one, hL0_step]; exact (adaMinInv_le_div one_ne_zero).trans_eq (div_one _))
      hlb
  have hs1_bd : (0.28698 : ℝ) < adaNAGS f g x₀ s₀ 1 ∧ adaNAGS f g x₀ s₀ 1 < 0.28699 := by
    rw [hs1_eq, lt_div_iff₀ (alphaSeq_pos 1), div_lt_iff₀ (alphaSeq_pos 1)]
    constructor <;> nlinarith only [hCl, hCu, ha1l, ha1u]
  have hg1 : g (adaNAGX f g x₀ s₀ 1) = adaNAGX f g x₀ s₀ 1 - 0.998 := by
    rw [hg_ge1 _ hx1_ge1]; dsimp [d]; ring
  have hg1_bd : (0.003363 : ℝ) < g (adaNAGX f g x₀ s₀ 1) ∧
      g (adaNAGX f g x₀ s₀ 1) < 0.003448 := by
    rw [hg1]; constructor <;> linarith only [hx1_bd.1, hx1_bd.2]
  have hCt3_bd : (0.251085 : ℝ) < adaNAGConst * thetaSeq 3 ∧
      adaNAGConst * thetaSeq 3 < 0.251086 := by
    constructor <;> nlinarith only [hCl, hCu, ht3l, ht3u]
  have hz2_bd : (1.000497 : ℝ) < adaNAGZ f g x₀ s₀ 2 ∧ adaNAGZ f g x₀ s₀ 2 < 1.000520 := by
    rw [adaNAGZ_succ, smul_eq_mul, hs1_eq, div_mul_cancel₀ _ (alphaSeq_pos 1).ne',
      show (1 : ℕ) + 2 = 3 by rfl]
    constructor <;> nlinarith only [hz1_bd.1, hz1_bd.2, hCt3_bd.1, hCt3_bd.2, hg1_bd.1, hg1_bd.2]
  have hy2_bd : (1.000373 : ℝ) < adaNAGY f g x₀ s₀ 1 ∧ adaNAGY f g x₀ s₀ 1 < 1.000484 := by
    rw [adaNAGY_def, smul_eq_mul]
    constructor <;>
      nlinarith only [hx1_bd.1, hx1_bd.2, hs1_bd.1, hs1_bd.2, hg1_bd.1, hg1_bd.2]
  have hw4_pos : 0 < 1 / thetaSeq 4 := one_div_pos.mpr (thetaSeq_pos 4)
  have hw4_lt : 1 / thetaSeq 4 < 1 :=
    (div_lt_one (thetaSeq_pos 4)).mpr (one_lt_thetaSeq_of_pos (by omega))
  have hx2_bd : (1.000373 : ℝ) < adaNAGX f g x₀ s₀ 2 ∧ adaNAGX f g x₀ s₀ 2 < 1.000520 := by
    rw [adaNAGX_succ, show (1 : ℕ) + 1 = 2 by rfl, smul_eq_mul, smul_eq_mul]
    exact conv_comb_mem_Ioo hw4_pos hw4_lt hy2_bd.1 (hy2_bd.2.trans (by norm_num))
      (by linarith only [hz2_bd.1]) hz2_bd.2
  have hx2_ge1 : 1 ≤ adaNAGX f g x₀ s₀ 2 :=
    (by norm_num : (1 : ℝ) ≤ 1.000373).trans hx2_bd.1.le
  have hL1_step : adaNAGL f g x₀ s₀ 1 = 1 := by
    rw [adaNAGL_def, show (1 : ℕ) + 1 = 2 by rfl]
    refine mtStepLip_ge_one hd1 hx1_ge1 hx2_ge1 ?_
    exact ne_of_gt (hx2_bd.2.trans (by linarith only [hx1_bd.1]))
  have hs2_eq : adaNAGS f g x₀ s₀ 2 = adaNAGConstTight / alphaSeq 2 := by
    rw [adaNAGS_succ_succ, hs1_eq, hL1_step, adaMinInv_of_ne_zero one_ne_zero, div_one]
    have hmul : (alphaSeq 1 / alphaSeq 2) * (adaNAGConst / alphaSeq 1) =
        adaNAGConst / alphaSeq 2 := by
      field_simp [(alphaSeq_pos 1).ne', (alphaSeq_pos 2).ne']
    have hrhs : alphaSeq 1 ^ 2 / (alphaSeq 2 + alphaSeq 1 ^ 2) =
        adaNAGConstTight / alphaSeq 2 := by
      rw [adaNAGConstTight_def]
      have hden : alphaSeq 2 + alphaSeq 1 ^ 2 ≠ 0 := by positivity
      field_simp [(alphaSeq_pos 2).ne', hden]
    rw [hmul, hrhs]
    exact min_eq_right (div_le_div_of_nonneg_right adaNAGConstTight_lt_adaNAGConst.le
      (alphaSeq_pos 2).le)
  have hs2_bd : (0.2252 : ℝ) < adaNAGS f g x₀ s₀ 2 ∧ adaNAGS f g x₀ s₀ 2 < 0.2253 := by
    rw [hs2_eq, lt_div_iff₀ (alphaSeq_pos 2), div_lt_iff₀ (alphaSeq_pos 2)]
    constructor <;> nlinarith only [hC1l, hC1u, ha2l, ha2u]
  have hg2 : g (adaNAGX f g x₀ s₀ 2) = adaNAGX f g x₀ s₀ 2 - 0.998 := by
    rw [hg_ge1 _ hx2_ge1]; dsimp [d]; ring
  have hg2_bd : (0.002373 : ℝ) < g (adaNAGX f g x₀ s₀ 2) ∧
      g (adaNAGX f g x₀ s₀ 2) < 0.002520 := by
    rw [hg2]; constructor <;> linarith only [hx2_bd.1, hx2_bd.2]
  have hC1t4_bd : (0.258423 : ℝ) < adaNAGConstTight * thetaSeq 4 ∧
      adaNAGConstTight * thetaSeq 4 < 0.258425 := by
    constructor <;> nlinarith only [hC1l, hC1u, ht4l, ht4u]
  have hz3_bd : (0.999845 : ℝ) < adaNAGZ f g x₀ s₀ 3 ∧ adaNAGZ f g x₀ s₀ 3 < 0.999907 := by
    rw [adaNAGZ_succ, smul_eq_mul, hs2_eq, div_mul_cancel₀ _ (alphaSeq_pos 2).ne',
      show (2 : ℕ) + 2 = 4 by rfl]
    constructor <;> nlinarith only [hz2_bd.1, hz2_bd.2, hC1t4_bd.1, hC1t4_bd.2, hg2_bd.1, hg2_bd.2]
  have hy3_bd : (0.999805 : ℝ) < adaNAGY f g x₀ s₀ 2 ∧ adaNAGY f g x₀ s₀ 2 < 0.999986 := by
    rw [adaNAGY_def, smul_eq_mul]
    constructor <;>
      nlinarith only [hx2_bd.1, hx2_bd.2, hs2_bd.1, hs2_bd.2, hg2_bd.1, hg2_bd.2]
  have hw5_pos : 0 < 1 / thetaSeq 5 := one_div_pos.mpr (thetaSeq_pos 5)
  have hw5_lt : 1 / thetaSeq 5 < 1 :=
    (div_lt_one (thetaSeq_pos 5)).mpr (one_lt_thetaSeq_of_pos (by omega))
  have hx3_bd : (0.999805 : ℝ) < adaNAGX f g x₀ s₀ 3 ∧ adaNAGX f g x₀ s₀ 3 < 0.999986 := by
    rw [adaNAGX_succ, show (2 : ℕ) + 1 = 3 by rfl, smul_eq_mul, smul_eq_mul]
    exact conv_comb_mem_Ioo hw5_pos hw5_lt hy3_bd.1 hy3_bd.2 (by linarith only [hz3_bd.1])
      (hz3_bd.2.trans (by norm_num))
  have hs3_eq : adaNAGS f g x₀ s₀ 3 = adaNAGConstTight / alphaSeq 3 := by
    have hlb : adaNAGConstTight / alphaSeq 3 ≤ adaNAGS f g x₀ s₀ 3 := by
      simpa only [hL₀, div_one, mul_one] using
        adaNAG_stepsize_lowerbound_L_smooth hconv hsmooth zero_lt_one
          (x₀ := x₀) (x₀Tilde := x₀Tilde) (s₀ := s₀) (by rw [hL₀]; norm_num)
          (by rw [hL₀, div_one]; exact adaNAGR0_lt.le) (by omega : 1 ≤ 3)
    have hub : adaNAGS f g x₀ s₀ 3 ≤ adaNAGConstTight / alphaSeq 3 := by
      rw [adaNAGS_succ_succ, hs2_eq]
      exact (adaMinInv_le_left _ _ _).trans_eq
        (by field_simp [(alphaSeq_pos 2).ne', (alphaSeq_pos 3).ne'])
    exact le_antisymm hub hlb
  have hs3_bd : (0.2122 : ℝ) < adaNAGS f g x₀ s₀ 3 ∧ adaNAGS f g x₀ s₀ 3 < 0.2123 := by
    rw [hs3_eq, lt_div_iff₀ (alphaSeq_pos 3), div_lt_iff₀ (alphaSeq_pos 3)]
    constructor <;> nlinarith only [hC1l, hC1u, ha3l, ha3u]
  have hg3 : g (adaNAGX f g x₀ s₀ 3) = d := by
    have hx3_gt0 : ¬ adaNAGX f g x₀ s₀ 3 ≤ 0 :=
      not_le.mpr ((by norm_num : (0 : ℝ) ≤ 0.999805).trans_lt hx3_bd.1)
    have hx3_gtd : ¬ adaNAGX f g x₀ s₀ 3 ≤ d :=
      not_le.mpr ((by norm_num [d] : d ≤ 0.999805).trans_lt hx3_bd.1)
    have hx3_le1 : adaNAGX f g x₀ s₀ 3 ≤ 1 := (hx3_bd.2.trans (by norm_num)).le
    have hphi : mtPhiG d (adaNAGX f g x₀ s₀ 3) = d := by dsimp [mtPhiG]; split_ifs; rfl
    have hpsi : mtPsiG (adaNAGX f g x₀ s₀ 3) = 0 := by dsimp [mtPsiG]; split_ifs; rfl
    dsimp [g, mtGrad]; rw [hphi, hpsi, add_zero]
  have hC1t5_bd : (0.300598 : ℝ) < adaNAGConstTight * thetaSeq 5 ∧
      adaNAGConstTight * thetaSeq 5 < 0.300599 := by
    constructor <;> nlinarith only [hC1l, hC1u, ht5l, ht5u]
  have hz4_bd : (0.999243 : ℝ) < adaNAGZ f g x₀ s₀ 4 ∧ adaNAGZ f g x₀ s₀ 4 < 0.999306 := by
    rw [adaNAGZ_succ, smul_eq_mul, hs3_eq, div_mul_cancel₀ _ (alphaSeq_pos 3).ne', hg3,
      show (3 : ℕ) + 2 = 5 by rfl]
    dsimp [d]; constructor <;> nlinarith only [hz3_bd.1, hz3_bd.2, hC1t5_bd.1, hC1t5_bd.2]
  have hy4_bd : (0.999380 : ℝ) < adaNAGY f g x₀ s₀ 3 ∧ adaNAGY f g x₀ s₀ 3 < 0.999562 := by
    rw [adaNAGY_def, smul_eq_mul, hg3]
    dsimp [d]; constructor <;> nlinarith only [hx3_bd.1, hx3_bd.2, hs3_bd.1, hs3_bd.2]
  have hw6_pos : 0 < 1 / thetaSeq 6 := one_div_pos.mpr (thetaSeq_pos 6)
  have hw6_lt : 1 / thetaSeq 6 < 1 :=
    (div_lt_one (thetaSeq_pos 6)).mpr (one_lt_thetaSeq_of_pos (by omega))
  have hx4_bd : (0.999243 : ℝ) < adaNAGX f g x₀ s₀ 4 ∧ adaNAGX f g x₀ s₀ 4 < 0.999562 := by
    rw [adaNAGX_succ, show (3 : ℕ) + 1 = 4 by rfl, smul_eq_mul, smul_eq_mul]
    exact conv_comb_mem_Ioo hw6_pos hw6_lt (by linarith only [hy4_bd.1]) hy4_bd.2
      hz4_bd.1 (hz4_bd.2.trans (by norm_num))
  exact ⟨hL₀, hs1_eq, hs2_eq,
    (by norm_num : (0.996 : ℝ) ≤ 0.999243).trans hx4_bd.1.le,
    (hx4_bd.2.trans (by norm_num)).le,
    (by norm_num : (0.996 : ℝ) ≤ 0.999243).trans hz4_bd.1.le,
    (hz4_bd.2.trans (by norm_num)).le⟩

private theorem mt_stepsize_eq {k : ℕ} (hk : 2 ≤ k) :
    let d : ℝ := 1 / 500
    adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 k = adaNAGConstTight / alphaSeq k := by
  intro d
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, _⟩ := mtFun_props hd hd1
  obtain ⟨hL₀, _, hs2, _, _, _, _⟩ := mt_init_and_steps
  have hlb : adaNAGConstTight / alphaSeq k ≤
      adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 k := by
    simpa only [hL₀, div_one, mul_one] using
      adaNAG_stepsize_lowerbound_L_smooth hconv hsmooth zero_lt_one
        (x₀ := 1 + 2 * d) (x₀Tilde := 1) (s₀ := 0.4255) (by rw [hL₀]; norm_num)
        (by rw [hL₀, div_one]; exact adaNAGR0_lt.le) (by omega : 1 ≤ k)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hub : ∀ m : ℕ,
      adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (m + 2) ≤
        adaNAGConstTight / alphaSeq (m + 2) := fun m ↦ by
    induction m with
    | zero => exact hs2.le
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 1) + 2 by omega, adaNAGS_succ_succ]
      refine (adaMinInv_le_left _ _ _).trans ?_
      have hmul := mul_le_mul_of_nonneg_left ih
        (div_nonneg (alphaSeq_pos (m + 2)).le (alphaSeq_pos (m + 3)).le)
      refine hmul.trans_eq ?_
      rw [div_mul_div_comm, mul_comm (alphaSeq (m + 2)),
        mul_div_mul_right _ _ (alphaSeq_pos (m + 2)).ne']
  exact le_antisymm (hub n) hlb

private theorem mt_relaxed_eq {N : ℕ} (hN : 3 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεb : ε ≤ barEpsilon N) (k : ℕ) :
    let d : ℝ := 1 / 500
    adaNAGRelaxedIter N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 k =
      adaNAGIter (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 k := by
  intro d
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, _⟩ := mtFun_props hd hd1
  induction k with
  | zero => exact (adaNAGRelaxedIter_eq_of_le ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255
      (Nat.zero_le N))
  | succ m ih =>
    have hxm : adaNAGRelaxedX N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m =
        adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m := by
      rw [adaNAGRelaxedX_def, adaNAGX_def, ih]
    have hzm : adaNAGRelaxedZ N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m =
        adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m := by
      rw [adaNAGRelaxedZ_def, adaNAGZ_def, ih]
    have hsm : adaNAGRelaxedS N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m =
        adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m := by
      rw [adaNAGRelaxedS_def, adaNAGS_def, ih]
    have hz1 : adaNAGRelaxedZ N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (m + 1) =
        adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (m + 1) := by
      rw [adaNAGRelaxedZ_succ, adaNAGZ_succ, hzm, hsm, hxm]
    have hx1 : adaNAGRelaxedX N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (m + 1) =
        adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (m + 1) := by
      rw [adaNAGRelaxedX_succ, adaNAGX_succ, adaNAGRelaxedY_def, adaNAGY_def, hxm, hsm, hz1]
    have hL1 : adaNAGRelaxedL N ε (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m =
        adaNAGL (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 m := by
      rw [adaNAGRelaxedL_def, adaNAGL_def, hxm, hx1]
    refine adaNAGState_ext
      (by rw [← adaNAGRelaxedX_def, ← adaNAGX_def, hx1])
      (by rw [← adaNAGRelaxedZ_def, ← adaNAGZ_def, hz1]) ?_
    rw [← adaNAGRelaxedS_def, ← adaNAGS_def]
    cases m with
    | zero => rw [adaNAGRelaxedS_one, adaNAGS_one, hL1]
    | succ r =>
      by_cases hlt : r + 1 < N
      · rw [adaNAGRelaxedS_succ_succ_of_lt ε _ _ _ _ hlt, adaNAGS_succ_succ, hsm, hL1]
      · have hge : N ≤ r + 1 := not_lt.mp hlt
        have hr2 : 2 ≤ r + 1 := by omega
        have hsr : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (r + 1) =
            adaNAGConstTight / alphaSeq (r + 1) := mt_stepsize_eq hr2
        have hsr2 : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (r + 2) =
            adaNAGConstTight / alphaSeq (r + 2) := mt_stepsize_eq (by omega)
        rw [adaNAGRelaxedS_succ_succ_of_ge ε _ _ _ _ hge, hsm, hsr, hL1, hsr2]
        have hprod : (alphaSeq (r + 1) / alphaSeq (r + 2)) *
            (adaNAGConstTight / alphaSeq (r + 1)) = adaNAGConstTight / alphaSeq (r + 2) := by
          rw [div_mul_div_comm, mul_comm (alphaSeq (r + 1)),
            mul_div_mul_right _ _ (alphaSeq_pos (r + 1)).ne']
        rw [hprod]
        have hL_nn : 0 ≤ adaNAGL (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (r + 1) :=
          adaNAGL_nonneg hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth) _ _ _
        have hL_le : adaNAGL (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (r + 1) ≤ 1 := by
          rw [adaNAGL_def]
          exact stepLipEst_le_of_hasLipschitzGrad zero_lt_one hconv hsmooth _ _
        have hc := adaNAGConst_le_relaxed_coeff hN hε0 hεb hge
        have hc' : adaNAGConstTight / alphaSeq (r + 2) ≤
            alphaSeq (r + 1) ^ 2 / (alphaSeq (r + 2) + alphaSeq (r + 1) ^ 2 * (1 + ε)) := by
          have hC := adaNAGConstTight_lt_adaNAGConst.le.trans hc
          have ha2 := alphaSeq_pos (r + 2)
          have hden : alphaSeq (r + 2) + alphaSeq (r + 1) ^ 2 * (1 + ε) ≠ 0 := by positivity
          have hid : (alphaSeq (r + 1) ^ 2 * alphaSeq (r + 2) /
              (alphaSeq (r + 2) + alphaSeq (r + 1) ^ 2 * (1 + ε))) / alphaSeq (r + 2) =
              alphaSeq (r + 1) ^ 2 / (alphaSeq (r + 2) + alphaSeq (r + 1) ^ 2 * (1 + ε)) := by
            field_simp [ha2.ne', hden]
          linarith [div_le_div_of_nonneg_right hC ha2.le]
        have harg_nn : 0 ≤ alphaSeq (r + 1) ^ 2 /
            (alphaSeq (r + 2) + alphaSeq (r + 1) ^ 2 * (1 + ε)) :=
          div_nonneg (sq_nonneg _)
            (add_nonneg (alphaSeq_pos (r + 2)).le (mul_nonneg (sq_nonneg _) (by linarith)))
        by_cases hLz : adaNAGL (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (r + 1) = 0
        · rw [hLz, adaMinInv_zero]
        · have hL_pos := lt_of_le_of_ne hL_nn (Ne.symm hLz)
          rw [adaMinInv_of_ne_zero hLz]
          exact min_eq_left (hc'.trans (le_div_self harg_nn hL_pos hL_le))

private theorem mt_le_one (n : ℕ) :
    let d : ℝ := 1 / 500
    adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) ≤ 1 ∧
      adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) ≤ 1 := by
  intro d
  obtain ⟨_, _, _, _, hx4, _, hz4⟩ := mt_init_and_steps
  induction n with
  | zero => exact ⟨hx4, hz4⟩
  | succ n ih =>
    have hg_nn : 0 ≤ mtGrad d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4)) :=
      (mtGrad_bounds (by norm_num [d]) ih.1).1
    have hs_pos : 0 < adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) := by
      rw [mt_stepsize_eq (by omega)]; exact div_pos adaNAGConstTight_pos (alphaSeq_pos (n + 4))
    have ha_pos := alphaSeq_pos (n + 4); have hth2 := thetaSeq_pos (n + 4 + 2)
    have hz_le : adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 5) ≤ 1 := by
      rw [show n + 5 = (n + 4) + 1 by omega, adaNAGZ_succ, smul_eq_mul]
      nlinarith [ih.2, mul_nonneg (mul_pos (mul_pos hs_pos ha_pos) hth2).le hg_nn]
    have hy_le : adaNAGY (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) ≤ 1 := by
      rw [adaNAGY_def, smul_eq_mul]
      nlinarith [ih.1, mul_nonneg hs_pos.le hg_nn]
    have hinv_pos : 0 < 1 / thetaSeq (n + 4 + 3) := one_div_pos.mpr (thetaSeq_pos (n + 4 + 3))
    have hinv_lt : 1 / thetaSeq (n + 4 + 3) < 1 :=
      (div_lt_one (thetaSeq_pos (n + 4 + 3))).mpr (one_lt_thetaSeq_of_pos (by omega))
    refine ⟨?_, hz_le⟩
    rw [show n + 5 = (n + 4) + 1 by omega, adaNAGX_succ, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hy_le (by linarith : 0 ≤ 1 - 1 / thetaSeq (n + 4 + 3))
    have h2 := mul_le_mul_of_nonneg_left hz_le hinv_pos.le
    linarith

private theorem mt_lb_ind (n : ℕ) :
    let d : ℝ := 1 / 500
    1 - ((0.01 : ℝ) * ((n : ℝ) + 4) ^ 2 + 0.25 * ((n : ℝ) + 4) + 1) * d ≤
        adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) ∧
      1 - (0.02 : ℝ) * ((n : ℝ) + 10) ^ 2 * d ≤
        adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) := by
  intro d
  obtain ⟨_, _, _, hx4, _, hz4, _⟩ := mt_init_and_steps
  induction n with
  | zero => dsimp [d]; constructor <;> linarith [hx4, hz4]
  | succ n ih =>
    have hg_le : mtGrad d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4)) ≤ d :=
      (mtGrad_bounds (by norm_num [d]) (mt_le_one n).1).2
    have hsm : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) =
        adaNAGConstTight / alphaSeq (n + 4) := mt_stepsize_eq (by omega)
    have hsm_pos : 0 < adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) := by
      rw [hsm]; exact div_pos adaNAGConstTight_pos (alphaSeq_pos (n + 4))
    have hsm_le : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) ≤ 0.22 := by
      rw [hsm, div_le_iff₀ (alphaSeq_pos (n + 4))]
      have ha := alphaSeq_mono_of_pos (by omega : 1 ≤ 3) (by omega : 3 ≤ n + 4)
      nlinarith [alphaSeq_three_bounds.1, adaNAGConstTight_bounds.2]
    have hsat : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) *
        alphaSeq (n + 4) * thetaSeq (n + 4 + 2) ≤
        0.078432 * (0.506 * ((n : ℝ) + 6) + 2.1) := by
      rw [hsm, div_mul_cancel₀ _ (alphaSeq_pos (n + 4)).ne']
      have hth := thetaSeq_le_linear_tight (n + 4 + 2)
      have := (thetaSeq_pos (n + 4 + 2)).le
      push_cast at hth
      nlinarith [adaNAGConstTight_bounds.2]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hz_next : 1 - (0.02 : ℝ) * (((n : ℝ) + 1) + 10) ^ 2 * d ≤
        adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 5) := by
      rw [show n + 5 = (n + 4) + 1 by omega, adaNAGZ_succ, smul_eq_mul]
      have hmul : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) *
          alphaSeq (n + 4) * thetaSeq (n + 4 + 2) *
            mtGrad d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4)) ≤
          0.078432 * (0.506 * ((n : ℝ) + 6) + 2.1) * d :=
        mul_le_mul hsat hg_le (mtGrad_bounds (by norm_num [d]) (mt_le_one n).1).1
          (by positivity)
      dsimp [d] at *; nlinarith [ih.2]
    refine ⟨?_, by push_cast; exact hz_next⟩
    rw [show n + 5 = (n + 4) + 1 by omega, adaNAGX_succ, adaNAGY_def, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    set yl : ℝ := 1 - ((0.01 : ℝ) * ((n : ℝ) + 4) ^ 2 + 0.25 * ((n : ℝ) + 4) + 1.22) * d
    set zl : ℝ := 1 - (0.02 : ℝ) * (((n : ℝ) + 1) + 10) ^ 2 * d
    have hy_ge : yl ≤ adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) -
        adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) *
          mtGrad d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4)) := by
      have hmg : adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) *
          mtGrad d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4)) ≤ 0.22 * d :=
        mul_le_mul hsm_le hg_le (mtGrad_bounds (by norm_num [d]) (mt_le_one n).1).1 (by norm_num)
      dsimp [yl, d] at *; linarith [ih.1]
    have hzl_le_yl : zl ≤ yl := by dsimp [yl, zl, d]; nlinarith
    have hth7_lb : ((n : ℝ) + 9) / 2 ≤ thetaSeq (n + 4 + 3) := by
      have := half_add_two_le_thetaSeq (n + 4 + 3); push_cast at this; linarith
    have hw_pos : 0 < 1 / thetaSeq (n + 4 + 3) := one_div_pos.mpr (thetaSeq_pos (n + 4 + 3))
    have hw_lt : 1 / thetaSeq (n + 4 + 3) < 1 :=
      (div_lt_one (thetaSeq_pos (n + 4 + 3))).mpr (one_lt_thetaSeq_of_pos (by omega))
    have hw_le : 1 / thetaSeq (n + 4 + 3) ≤ 2 / ((n : ℝ) + 9) := by
      rw [one_div_le (thetaSeq_pos (n + 4 + 3)) (by positivity)]
      linarith
    have hcomb1 : (1 - 1 / thetaSeq (n + 4 + 3)) * yl + (1 / thetaSeq (n + 4 + 3)) * zl ≤
        (1 - 1 / thetaSeq (n + 4 + 3)) *
            (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) -
              adaNAGS (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4) *
                mtGrad d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 4))) +
          (1 / thetaSeq (n + 4 + 3)) * adaNAGZ (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 (n + 5) :=
      add_le_add (mul_le_mul_of_nonneg_left hy_ge (by linarith))
        (mul_le_mul_of_nonneg_left hz_next hw_pos.le)
    have hcomb2 : (1 - 2 / ((n : ℝ) + 9)) * yl + (2 / ((n : ℝ) + 9)) * zl ≤
        (1 - 1 / thetaSeq (n + 4 + 3)) * yl + (1 / thetaSeq (n + 4 + 3)) * zl := by
      have hmul := mul_le_mul_of_nonneg_right hw_le (sub_nonneg.mpr hzl_le_yl)
      linarith
    have hden : (n : ℝ) + 9 ≠ 0 := by positivity
    have hpoly : 1 - ((0.01 : ℝ) * (((n : ℝ) + 1) + 4) ^ 2 + 0.25 * (((n : ℝ) + 1) + 4) + 1) * d ≤
        (1 - 2 / ((n : ℝ) + 9)) * yl + (2 / ((n : ℝ) + 9)) * zl := by
      rw [← sub_nonneg]
      have hid : ((1 - 2 / ((n : ℝ) + 9)) * yl + (2 / ((n : ℝ) + 9)) * zl) -
          (1 - ((0.01 : ℝ) * (((n : ℝ) + 1) + 4) ^ 2 +
            0.25 * (((n : ℝ) + 1) + 4) + 1) * d) =
          d * (0.08 * (n : ℝ) + 1) / ((n : ℝ) + 9) := by
        dsimp [yl, zl]; field_simp [hden]; ring
      rw [hid]; dsimp [d]; positivity
    exact (hpoly.trans (hcomb2.trans hcomb1)).trans_eq' (by push_cast; rfl)

/-- **Counterexample to the literal `5.5` and `22` constants in `thm:main_tight` even with
exact initial energy `adaNAGRExact`**: on `mtFun (1 / 500)` over `ℝ` with `x₀ = 1 + 2 / 500`,
`x₀Tilde = 1`, `xStar = 0` (`L₀ = L = 1`), `AdaNAG` violates both the `5.5 / θ_{k+2}²` and
`22 / (k + 4)²` bounds at `k = 152` for both `adaNAGRExact` and `adaNAGRRep`. -/
theorem adaNAG_main_tight_exact_5_5_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 1 ∧
        let s₀ := 0.4255 / initialGuessL0 g x₀ x₀Tilde
        let x152 := adaNAGX f g x₀ s₀ 152
        let R_ex := adaNAGRExact g x₀ s₀ 1 xStar
        let R_rep := adaNAGRRep g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar
        (5.5 * 1 / thetaSeq (152 + 2) ^ 2) * R_ex < f x152 - f xStar ∧
        (22 * 1 / ((152 : ℝ) + 4) ^ 2) * R_ex < f x152 - f xStar ∧
        (5.5 * 1 / thetaSeq (152 + 2) ^ 2) * R_rep < f x152 - f xStar ∧
        (22 * 1 / ((152 : ℝ) + 4) ^ 2) * R_rep < f x152 - f xStar := by
  let d : ℝ := 1 / 500
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, hmin⟩ := mtFun_props hd hd1
  obtain ⟨hL₀, _, _, _, _, _, _⟩ := mt_init_and_steps
  refine ⟨mtFun d, mtGrad d, 1 + 2 * d, 1, 0, hconv, hsmooth, hmin, hL₀, ?_⟩
  dsimp only; rw [hL₀, div_one]
  have hx152_lb := (mt_lb_ind 148).1
  norm_num [d] at hx152_lb
  have hf152_lb : d * adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152 - d ^ 2 / 2 ≤
      mtFun d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152) :=
    mtFun_ge_linear hd (by dsimp [d]; linarith only [hx152_lb])
  have hf0 : mtFun d 0 = 0 := by simp [mtFun, mtPhi, mtPsi]
  have hR_le : adaNAGRExact (mtGrad d) (1 + 2 * d) 0.4255 1 0 ≤
      adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 := by
    simpa only [div_one] using
      adaNAGRExact_le_adaNAGRRep (mtGrad d) (1 + 2 * d) one_pos zero_lt_one 0
  have hR_rep_val : adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 =
      (1 + 2 * d) ^ 2 + 0.31 * (1 - 1.4) * (3 * d) ^ 2 := by
    rw [adaNAGRRep_def]
    have hg0 : mtGrad d (1 + 2 * d) = 3 * d := by dsimp [mtGrad, mtPhiG, mtPsiG, d]; norm_num
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hR_nn : 0 ≤ adaNAGRExact (mtGrad d) (1 + 2 * d) 0.4255 1 0 :=
    adaNAGRExact_nonneg hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth) (1 + 2 * d) hmin
      (by norm_num) zero_lt_one fun u _ v _ ↦ hsmooth.lipschitz u v
  have hR_rep_nn : 0 ≤ adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 := hR_nn.trans hR_le
  have hpoly_lt : (22 * 1 / ((152 : ℝ) + 4) ^ 2) *
      adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 <
      mtFun d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152) - mtFun d 0 := by
    rw [hR_rep_val, hf0, sub_zero]; dsimp [d] at *; linarith only [hx152_lb, hf152_lb]
  have h55_le : 5.5 * 1 / thetaSeq (152 + 2) ^ 2 ≤ 22 * 1 / ((152 : ℝ) + 4) ^ 2 := by
    have hth := half_add_two_le_thetaSeq 154; push_cast at hth
    have h4th : ((152 : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq (152 + 2) ^ 2 := by
      have h78 : (78 : ℝ) ≤ thetaSeq 154 := by linarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 78) h78 2]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 22) (by norm_num) h4th
    linarith [show (22 : ℝ) / (4 * thetaSeq (152 + 2) ^ 2) =
      5.5 * 1 / thetaSeq (152 + 2) ^ 2 by ring]
  have hex_poly : (22 * 1 / ((152 : ℝ) + 4) ^ 2) *
      adaNAGRExact (mtGrad d) (1 + 2 * d) 0.4255 1 0 <
      mtFun d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152) - mtFun d 0 :=
    (mul_le_mul_of_nonneg_left hR_le (by norm_num)).trans_lt hpoly_lt
  exact ⟨(mul_le_mul_of_nonneg_right h55_le hR_nn).trans_lt hex_poly, hex_poly,
    (mul_le_mul_of_nonneg_right h55_le hR_rep_nn).trans_lt hpoly_lt, hpoly_lt⟩

/-- **Counterexample to the literal `5.5` and `22` constants in `thm:adanag_local_smooth` and
`prop:adanag_local_smooth` even with exact `adaNAGRExact`**: on `mtFun (1 / 500)` over `ℝ`, for
every `3 ≤ N` and `0 ≤ ε ≤ barEpsilon N`, relaxed AdaNAG coincides with AdaNAG for all `k` and
violates both `5.5 / θ_{k+2}²` and `22 / (k + 4)²` at `k = 152` for `adaNAGRExact` and
`adaNAGRRep`. -/
theorem adaNAGRelaxed_local_smooth_5_5_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 1 ∧
        ∀ {N : ℕ}, 3 ≤ N → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ barEpsilon N →
          let s₀ := 0.4255 / initialGuessL0 g x₀ x₀Tilde
          let x152 := adaNAGRelaxedX N ε f g x₀ s₀ 152
          let R_ex := adaNAGRExact g x₀ s₀ 1 xStar
          let R_rep := adaNAGRRep g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar
          (5.5 * 1 / thetaSeq (152 + 2) ^ 2) * R_ex < f x152 - f xStar ∧
          (22 * 1 / ((152 : ℝ) + 4) ^ 2) * R_ex < f x152 - f xStar ∧
          (5.5 * 1 / thetaSeq (152 + 2) ^ 2) * R_rep < f x152 - f xStar ∧
          (22 * 1 / ((152 : ℝ) + 4) ^ 2) * R_rep < f x152 - f xStar := by
  let d : ℝ := 1 / 500
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, hmin⟩ := mtFun_props hd hd1
  obtain ⟨hL₀, _, _, _, _, _, _⟩ := mt_init_and_steps
  refine ⟨mtFun d, mtGrad d, 1 + 2 * d, 1, 0, hconv, hsmooth, hmin, hL₀,
    fun {N} hN {ε} hε0 hεb ↦ ?_⟩
  dsimp only; rw [hL₀, div_one, adaNAGRelaxedX_def, congrArg (·.x) (mt_relaxed_eq hN hε0 hεb 152),
    ← adaNAGX_def]
  have hx152_lb := (mt_lb_ind 148).1
  norm_num [d] at hx152_lb
  have hf152_lb : d * adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152 - d ^ 2 / 2 ≤
      mtFun d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152) :=
    mtFun_ge_linear hd (by dsimp [d]; linarith only [hx152_lb])
  have hf0 : mtFun d 0 = 0 := by simp [mtFun, mtPhi, mtPsi]
  have hR_le : adaNAGRExact (mtGrad d) (1 + 2 * d) 0.4255 1 0 ≤
      adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 := by
    simpa only [div_one] using
      adaNAGRExact_le_adaNAGRRep (mtGrad d) (1 + 2 * d) one_pos zero_lt_one 0
  have hR_rep_val : adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 =
      (1 + 2 * d) ^ 2 + 0.31 * (1 - 1.4) * (3 * d) ^ 2 := by
    rw [adaNAGRRep_def]
    have hg0 : mtGrad d (1 + 2 * d) = 3 * d := by dsimp [mtGrad, mtPhiG, mtPsiG, d]; norm_num
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have hR_nn : 0 ≤ adaNAGRExact (mtGrad d) (1 + 2 * d) 0.4255 1 0 :=
    adaNAGRExact_nonneg hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth) (1 + 2 * d) hmin
      (by norm_num) zero_lt_one fun u _ v _ ↦ hsmooth.lipschitz u v
  have hR_rep_nn : 0 ≤ adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 := hR_nn.trans hR_le
  have hpoly_lt : (22 * 1 / ((152 : ℝ) + 4) ^ 2) *
      adaNAGRRep (mtGrad d) (1 + 2 * d) 1 1 0 <
      mtFun d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152) - mtFun d 0 := by
    rw [hR_rep_val, hf0, sub_zero]; dsimp [d] at *; linarith only [hx152_lb, hf152_lb]
  have h55_le : 5.5 * 1 / thetaSeq (152 + 2) ^ 2 ≤ 22 * 1 / ((152 : ℝ) + 4) ^ 2 := by
    have hth := half_add_two_le_thetaSeq 154; push_cast at hth
    have h4th : ((152 : ℝ) + 4) ^ 2 ≤ 4 * thetaSeq (152 + 2) ^ 2 := by
      have h78 : (78 : ℝ) ≤ thetaSeq 154 := by linarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 78) h78 2]
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 22) (by norm_num) h4th
    linarith [show (22 : ℝ) / (4 * thetaSeq (152 + 2) ^ 2) =
      5.5 * 1 / thetaSeq (152 + 2) ^ 2 by ring]
  have hex_poly : (22 * 1 / ((152 : ℝ) + 4) ^ 2) *
      adaNAGRExact (mtGrad d) (1 + 2 * d) 0.4255 1 0 <
      mtFun d (adaNAGX (mtFun d) (mtGrad d) (1 + 2 * d) 0.4255 152) - mtFun d 0 :=
    (mul_le_mul_of_nonneg_left hR_le (by norm_num)).trans_lt hpoly_lt
  exact ⟨(mul_le_mul_of_nonneg_right h55_le hR_nn).trans_lt hex_poly, hex_poly,
    (mul_le_mul_of_nonneg_right h55_le hR_rep_nn).trans_lt hpoly_lt, hpoly_lt⟩

end LiteralMainTightConstants

end Papers.arxiv_2505_11670
