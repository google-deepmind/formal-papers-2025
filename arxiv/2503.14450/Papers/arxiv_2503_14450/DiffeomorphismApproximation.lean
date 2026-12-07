module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_14450.CircleDiffeomorphisms
public import Papers.arxiv_2503_14450.DiffeomorphismApproximationCore
public import Papers.arxiv_2503_14450.VectorFieldFlows

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.AddCircle
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Diffeomorphism Approximation by Controlled Vector-Field Flows on $\mathbb{T}$

This module proves under standard Lean axioms that every orientation-preserving smooth circle
diffeomorphism $P \in \mathrm{Diff}^0(\mathbb{T})$ lies in the $C^1([0, 2\pi])$-closure of
finite compositions of autonomous flows of $\{g_0, g_1, g_2\} =
\{\partial_x, \sin(x)\partial_x, \sin(2x)\partial_x\}$ — and deduces strong $L^2(\mathbb{T},
\mathbb{C})$ half-density approximation — for Eugenio Pozzoli and Alessandro Scagliotti,
*Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».inGenFlowC1Closure_of_diffZero`: global $C^1([0, 2\pi])$-density
  of controlled-generator flow words in $\mathrm{Diff}^0(\mathbb{T})$ via straight-line
  isotopy and piecewise-autonomous time-slicing.
* `Papers.«arxiv-2503.14450».exists_seq_genFlowWord_tendsto_halfDensityHaarEquiv`,
  `Papers.«arxiv-2503.14450».exists_genFlowWord_halfDensityHaarEquiv_approx`,
  `Papers.«arxiv-2503.14450».exists_seq_genFlowWord_tendsto_halfDensityVolEquiv`,
  `Papers.«arxiv-2503.14450».exists_genFlowWord_halfDensityVolEquiv_approx`: strong $L^2$
  half-density approximation of $|DP|^{1/2}(\psi_0 \circ P)$ by finite compositions of flows of
  $\{g_0, g_1, g_2\}$.

## Source correspondence

* `main.tex`, Section 2 (lines 269–294).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Papers.arxiv_2503_14450

private lemma contDiff_deriv_infty' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma exists_shift_mem_Icc_two_pi' (x : ℝ) :
    ∃ m : ℤ, x - (m : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  refine ⟨⌊x / (2 * Real.pi)⌋, ?_⟩
  have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

private lemma periodic_apply_shift' {α : Type*} {g : ℝ → α}
    (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) (m : ℤ) :
    g x = g (x - (m : ℝ) * (2 * Real.pi)) := by
  simpa only [zsmul_eq_mul, sub_add_cancel] using hper.zsmul m (x - (m : ℝ) * (2 * Real.pi))

private lemma exists_bound_of_periodic_cont' {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi' x
  rw [periodic_apply_shift' hper x m]
  exact (Real.norm_eq_abs _ ▸ hB _ hm).trans (le_max_left _ _)

private lemma exists_lip_of_smooth_periodic' {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |g x - g y| ≤ L * |x - y| := by
  have hper_d : Function.Periodic (deriv g) (2 * Real.pi) := fun x ↦ by
    have hfun : deriv (fun y ↦ g (y + 2 * Real.pi)) x = deriv g (x + 2 * Real.pi) := by
      simpa using deriv_comp_add_const (x := x) g (2 * Real.pi)
    rw [funext hper] at hfun; exact hfun.symm
  obtain ⟨L, hL0, hL⟩ := exists_bound_of_periodic_cont'
    (contDiff_deriv_infty' hg).continuous hper_d
  refine ⟨L, hL0, fun x y ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hg.differentiable (by simp) z)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hL z) (mem_univ y) (mem_univ x)

private lemma abs_exp_sub_exp_le' {a b B : ℝ} (hb : |b| ≤ B) (hab : |a - b| ≤ 1) :
    |Real.exp a - Real.exp b| ≤ Real.exp (B + 1) * |a - b| := by
  have hbB := abs_le.mp hb; have hab1 := abs_le.mp hab
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-(B + 1)) (B + 1)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ Real.differentiableAt_exp)
      (fun z hz ↦ by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
        exact Real.exp_le_exp.mpr hz.2)
      (⟨by linarith, by linarith⟩ : b ∈ Icc (-(B + 1)) (B + 1))
      (⟨by linarith, by linarith⟩ : a ∈ Icc (-(B + 1)) (B + 1))

private lemma discrete_gronwall_zero' {u : ℕ → ℝ} {a b : ℝ} (hu0 : u 0 = 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ)
    (hstep : ∀ k < n, u (k + 1) ≤ Real.exp a * u k + b) :
    ∀ k ≤ n, u k ≤ (k : ℝ) * b * Real.exp ((k : ℝ) * a) := by
  intro k hk
  induction k with
  | zero => simp [hu0]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    have hexp_ge : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * a) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) ha)
    calc u (k + 1)
      _ ≤ Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) + b :=
          (hstep k hk_lt).trans (add_le_add_left
            (mul_le_mul_of_nonneg_left (ih hk_lt.le) (Real.exp_pos a).le) b)
      _ = (k : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) + b := by
          rw [show Real.exp a * ((k : ℝ) * b * Real.exp ((k : ℝ) * a)) =
              (k : ℝ) * b * (Real.exp a * Real.exp ((k : ℝ) * a)) by ring, ← Real.exp_add,
            show a + (k : ℝ) * a = ((k + 1 : ℕ) : ℝ) * a by push_cast; ring]
      _ ≤ (k : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) +
            b * Real.exp (((k + 1 : ℕ) : ℝ) * a) :=
          add_le_add_right (le_mul_of_one_le_right hb hexp_ge) _
      _ = ((k + 1 : ℕ) : ℝ) * b * Real.exp (((k + 1 : ℕ) : ℝ) * a) := by push_cast; ring

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clamp01_sub_le (t₁ t₂ : ℝ) : |clamp01 t₁ - clamp01 t₂| ≤ |t₁ - t₂| := by
  dsimp [clamp01]
  have hmin : |min 1 t₁ - min 1 t₂| ≤ |t₁ - t₂| := by
    rcases le_total 1 t₁ with h1 | h1 <;> rcases le_total 1 t₂ with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h1, min_eq_right h2, abs_sub_comm]
      rw [abs_le]; constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
    · rw [min_eq_right h1, min_eq_left h2]
      rw [abs_le]; constructor <;> linarith [le_abs_self (t₁ - t₂), neg_le_abs (t₁ - t₂)]
    · rw [min_eq_right h1, min_eq_right h2]
  rcases le_total 0 (min 1 t₁) with g1 | g1 <;> rcases le_total 0 (min 1 t₂) with g2 | g2
  · rw [max_eq_right g1, max_eq_right g2]; exact hmin
  · rw [max_eq_right g1, max_eq_left g2, sub_zero, abs_of_nonneg g1]
    exact (by linarith [le_abs_self (min 1 t₁ - min 1 t₂)] :
      min 1 t₁ ≤ |min 1 t₁ - min 1 t₂|).trans hmin
  · rw [max_eq_left g1, max_eq_right g2, zero_sub, abs_neg, abs_of_nonneg g2]
    exact (by linarith [neg_le_abs (min 1 t₁ - min 1 t₂)] :
      min 1 t₂ ≤ |min 1 t₁ - min 1 t₂|).trans hmin
  · rw [max_eq_left g1, max_eq_left g2, sub_self, abs_zero]; exact abs_nonneg _

private def isoChainLift (v : ℝ → ℝ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => autFlowLift (v ((k : ℝ) / (N : ℝ))) (1 / (N : ℝ)) ∘ isoChainLift v N k

private def isoChainDiffZero {v : ℝ → ℝ → ℝ} (hv : ∀ t, IsSmoothPeriodicVec (v t)) (N : ℕ) :
    ℕ → DiffZero
  | 0 => 1
  | k + 1 => autFlowDiffZero (hv ((k : ℝ) / (N : ℝ))) (1 / (N : ℝ)) * isoChainDiffZero hv N k

private lemma isoChainDiffZero_coe {v : ℝ → ℝ → ℝ} (hv : ∀ t, IsSmoothPeriodicVec (v t))
    (N k : ℕ) (x : ℝ) :
    (isoChainDiffZero hv N k).1 (x : Torus1) = (isoChainLift v N k x : Torus1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (autFlowDiffZero _ _).1 ((isoChainDiffZero hv N k).1 (x : Torus1)) = _
    rw [ih, autFlowDiffZero_coe]; rfl

private lemma isSmoothPosLift_isoChainLift {v : ℝ → ℝ → ℝ} (hv : ∀ t, IsSmoothPeriodicVec (v t))
    (N k : ℕ) : IsSmoothPosLift (isoChainLift v N k) := by
  induction k with
  | zero => exact isSmoothPosLift_id
  | succ k ih => exact (isSmoothPosLift_autFlowLift (hv _) _).comp ih

private lemma inGenFlowC1Closure_isoChainDiffZero {v : ℝ → ℝ → ℝ}
    (hv : ∀ t, IsSmoothPeriodicVec (v t)) (N k : ℕ) :
    InGenFlowC1Closure (isoChainDiffZero hv N k) := by
  induction k with
  | zero => exact inGenFlowC1Closure_one
  | succ k ih => exact (inGenFlowC1Closure_autFlowDiffZero (hv _) _).mul ih

private lemma deriv_isoChainLift_eq_exp_sum {v : ℝ → ℝ → ℝ} (hv : ∀ t, IsSmoothPeriodicVec (v t))
    (N k : ℕ) (x : ℝ) :
    deriv (isoChainLift v N k) x =
      Real.exp (∑ j ∈ Finset.range k,
        ∫ s in (0 : ℝ)..(1 / (N : ℝ)),
          deriv (v ((j : ℝ) / (N : ℝ)))
            (autFlowLift (v ((j : ℝ) / (N : ℝ))) s (isoChainLift v N j x))) := by
  induction k with
  | zero => simp [isoChainLift]
  | succ k ih =>
    change deriv (autFlowLift (v ((k : ℝ) / (N : ℝ))) (1 / (N : ℝ)) ∘ isoChainLift v N k) x = _
    rw [deriv_comp x ((contDiff_autFlowLift_space (hv _) _).differentiable (by simp) _)
        ((isSmoothPosLift_isoChainLift hv N k).1.differentiable (by simp) x),
      deriv_autFlowLift_eq_exp_integral (hv _) _ _, ih, ← Real.exp_add, Finset.sum_range_succ,
      add_comm]

/-- **Global $C^1$-density of controlled vector-field flows in $\mathrm{Diff}^0(\mathbb{T})$**:
every smooth orientation-preserving circle diffeomorphism $P \in \mathrm{Diff}^0(\mathbb{T})$ lies
in the $C^1([0, 2\pi])$-closure of finite compositions of autonomous flows of
$\{g_0, g_1, g_2\} = \{\partial_x, \sin(x)\partial_x, \sin(2x)\partial_x\}$. -/
theorem inGenFlowC1Closure_of_diffZero (P : DiffZero) : InGenFlowC1Closure P := by
  obtain ⟨F, hFs, hP_coe, hF_per, hF_pos⟩ := exists_lift_of_diffZero P
  have hF : IsSmoothPosLift F := ⟨hFs, hF_per, hF_pos⟩
  obtain ⟨c_min, M_F, hc_pos, hc_le, hM_le⟩ := AddCircle.exists_pos_le_deriv_le_of_lift
    (T := 2 * Real.pi) (fun x ↦ (hFs.differentiable (by simp) x).hasDerivAt) hF_per
    (contDiff_deriv_infty' hFs).continuous hF_pos
  set c₀ := min 1 c_min
  have hc₀_pos : 0 < c₀ := lt_min one_pos hc_pos
  let F_iso : ℝ → ℝ → ℝ := fun t x ↦ x + clamp01 t * (F x - x)
  have hF_iso_s (t : ℝ) : ContDiff ℝ ∞ (F_iso t) :=
    contDiff_id.add (contDiff_const.mul (hFs.sub contDiff_id))
  have hF_iso_per (t x : ℝ) : F_iso t (x + 2 * Real.pi) = F_iso t x + 2 * Real.pi :=
    AddCircle.add_mul_sub_add_period hF_per (clamp01 t) x
  have hF_iso_hd (t x : ℝ) :
      HasDerivAt (F_iso t) (1 - clamp01 t + clamp01 t * deriv F x) x :=
    AddCircle.hasDerivAt_add_mul_sub (hFs.differentiable (by simp) x).hasDerivAt (clamp01 t)
  have hF_iso_ge (t x : ℝ) : c₀ ≤ 1 - clamp01 t + clamp01 t * deriv F x := by
    have hw := clamp01_mem t
    have hc1 : c₀ ≤ 1 := min_le_left _ _
    have hc2 : c₀ ≤ deriv F x := (min_le_right _ _).trans (hc_le x)
    nlinarith [hw.1, hw.2]
  have hF_iso_pos (t x : ℝ) : 0 < 1 - clamp01 t + clamp01 t * deriv F x :=
    hc₀_pos.trans_le (hF_iso_ge t x)
  have hex_inv (t : ℝ) := AddCircle.exists_lift_inverse (T := 2 * Real.pi)
    (hF_iso_hd t) (hF_iso_per t) (hF_iso_pos t)
  choose G_iso hGF hFG hG_per hG_hd using hex_inv
  have hG_smooth (t : ℝ) : ContDiff ℝ ∞ (G_iso t) := by
    have hmono : StrictMono (F_iso t) := strictMono_of_hasDerivAt_pos (hF_iso_hd t) (hF_iso_pos t)
    let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (F_iso t) hmono (fun y ↦ ⟨G_iso t y, hFG t y⟩)
    have he_symm : (e.toHomeomorph.symm : ℝ → ℝ) = G_iso t :=
      funext fun y ↦ hmono.injective ((e.apply_symm_apply y).trans (hFG t y).symm)
    rw [← he_symm]
    exact e.toHomeomorph.contDiff_symm_deriv (fun x ↦ (hF_iso_pos t x).ne')
      (hF_iso_hd t) (hF_iso_s t)
  let v : ℝ → ℝ → ℝ := fun t y ↦ F (G_iso t y) - G_iso t y
  have hv (t : ℝ) : IsSmoothPeriodicVec (v t) :=
    ⟨(hFs.comp (hG_smooth t)).sub (hG_smooth t), fun y ↦ by
      dsimp [v]; rw [hG_per t y, hF_per (G_iso t y)]; ring⟩
  have hv_deriv (t y : ℝ) : deriv (v t) y =
      (deriv F (G_iso t y) - 1) * (1 - clamp01 t + clamp01 t * deriv F (G_iso t y))⁻¹ := by
    have hd := (((hFs.differentiable (by simp) (G_iso t y)).hasDerivAt.comp y (hG_hd t y)).sub
      (hG_hd t y))
    exact hd.deriv.trans (by ring)
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := exists_bound_of_periodic_cont'
    (hFs.sub contDiff_id).continuous (AddCircle.periodic_sub_of_lift hF_per)
  obtain ⟨L_disp, hLd_nn, hL_disp⟩ := exists_lip_of_smooth_periodic'
    (hFs.sub contDiff_id) (AddCircle.periodic_sub_of_lift hF_per)
  obtain ⟨L_F', hLF'_nn, hL_F'⟩ := exists_lip_of_smooth_periodic' (contDiff_deriv_infty' hFs)
    (AddCircle.periodic_deriv_of_lift (fun x ↦ (hFs.differentiable (by simp) x).hasDerivAt) hF_per)
  have hG_lip (t₁ t₂ y₁ y₂ : ℝ) :
      |G_iso t₁ y₁ - G_iso t₂ y₂| ≤ c₀⁻¹ * (|y₁ - y₂| + B₀ * |t₁ - t₂|) := by
    have hGt1_lip (z₁ z₂ : ℝ) : |G_iso t₁ z₁ - G_iso t₁ z₂| ≤ c₀⁻¹ * |z₁ - z₂| := by
      simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ (hG_hd t₁ z).differentiableAt)
        (fun z _ ↦ by
          rw [(hG_hd t₁ z).deriv, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (hF_iso_pos t₁ _))]
          exact inv_anti₀ hc₀_pos (hF_iso_ge t₁ _)) (mem_univ z₂) (mem_univ z₁)
    set x₂ := G_iso t₂ y₂
    have hx₂ : G_iso t₁ (F_iso t₁ x₂) = x₂ := hGF t₁ x₂
    have hy₂ : F_iso t₂ x₂ = y₂ := hFG t₂ y₂
    calc |G_iso t₁ y₁ - x₂|
      _ = |G_iso t₁ y₁ - G_iso t₁ (F_iso t₁ x₂)| := by rw [hx₂]
      _ ≤ c₀⁻¹ * |y₁ - F_iso t₁ x₂| := hGt1_lip _ _
      _ ≤ c₀⁻¹ * (|y₁ - y₂| + |F_iso t₂ x₂ - F_iso t₁ x₂|) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₀_pos.le)
          rw [← hy₂]; simpa using abs_add_le (y₁ - F_iso t₂ x₂) (F_iso t₂ x₂ - F_iso t₁ x₂)
      _ ≤ c₀⁻¹ * (|y₁ - y₂| + B₀ * |t₁ - t₂|) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (inv_nonneg.mpr hc₀_pos.le)
          change |(x₂ + clamp01 t₂ * (F x₂ - x₂)) - (x₂ + clamp01 t₁ * (F x₂ - x₂))| ≤ _
          rw [show (x₂ + clamp01 t₂ * (F x₂ - x₂)) - (x₂ + clamp01 t₁ * (F x₂ - x₂)) =
            (F x₂ - x₂) * (clamp01 t₂ - clamp01 t₁) by ring, abs_mul,
            abs_sub_comm (clamp01 t₂) (clamp01 t₁)]
          exact mul_le_mul (by simpa only [Pi.sub_apply, id_eq] using hB₀ x₂)
            (abs_clamp01_sub_le t₁ t₂) (abs_nonneg _) hB₀_nn
  set K_G := c₀⁻¹ * (1 + B₀)
  have hG_lip' (t₁ t₂ y₁ y₂ : ℝ) :
      |G_iso t₁ y₁ - G_iso t₂ y₂| ≤ K_G * (|t₁ - t₂| + |y₁ - y₂|) := by
    have h0 : 0 ≤ c₀⁻¹ := inv_nonneg.mpr hc₀_pos.le
    have ht : 0 ≤ |t₁ - t₂| := abs_nonneg _
    have hy : 0 ≤ |y₁ - y₂| := abs_nonneg _
    have hle1 : |y₁ - y₂| + B₀ * |t₁ - t₂| ≤ (1 + B₀) * (|t₁ - t₂| + |y₁ - y₂|) := by
      nlinarith
    exact (hG_lip t₁ t₂ y₁ y₂).trans ((mul_le_mul_of_nonneg_left hle1 h0).trans_eq (by
      dsimp [K_G]; ring))
  set K_v := L_disp * K_G
  have hv_lip (t₁ t₂ y₁ y₂ : ℝ) : |v t₁ y₁ - v t₂ y₂| ≤ K_v * (|t₁ - t₂| + |y₁ - y₂|) :=
    (hL_disp (G_iso t₁ y₁) (G_iso t₂ y₂)).trans
      ((mul_le_mul_of_nonneg_left (hG_lip' t₁ t₂ y₁ y₂) hLd_nn).trans_eq (by dsimp [K_v]; ring))
  have hv_bnd (t y : ℝ) : |v t y| ≤ B₀ := by
    simpa only [v, Pi.sub_apply, id_eq] using hB₀ (G_iso t y)
  obtain ⟨M_Fp1, hMFp1_nn, hMFp1⟩ := exists_bound_of_periodic_cont'
    ((contDiff_deriv_infty' hFs).sub contDiff_const).continuous
    ((AddCircle.periodic_deriv_of_lift (fun x ↦ (hFs.differentiable (by simp) x).hasDerivAt)
      hF_per).sub (fun _ ↦ rfl))
  set K_dv := (L_F' * K_G + M_Fp1 ^ 2) / c₀ ^ 2
  have hdv_lip (t₁ t₂ y₁ y₂ : ℝ) :
      |deriv (v t₁) y₁ - deriv (v t₂) y₂| ≤ K_dv * (|t₁ - t₂| + |y₁ - y₂|) := by
    rw [hv_deriv, hv_deriv]
    set d₁ := deriv F (G_iso t₁ y₁); set d₂ := deriv F (G_iso t₂ y₂)
    set D₁ := 1 - clamp01 t₁ + clamp01 t₁ * d₁
    set D₂ := 1 - clamp01 t₂ + clamp01 t₂ * d₂
    have hD₁_pos : 0 < D₁ := hF_iso_pos t₁ _; have hD₂_pos : 0 < D₂ := hF_iso_pos t₂ _
    have hfrac : (d₁ - 1) * D₁⁻¹ - (d₂ - 1) * D₂⁻¹ =
        ((d₁ - d₂) - (clamp01 t₁ - clamp01 t₂) * (d₁ - 1) * (d₂ - 1)) / (D₁ * D₂) := by
      have h1 := hD₁_pos.ne'; have h2 := hD₂_pos.ne'
      field_simp; ring
    rw [hfrac, abs_div, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
    have hden : c₀ ^ 2 ≤ D₁ * D₂ := by
      rw [sq]; exact mul_le_mul (hF_iso_ge t₁ _) (hF_iso_ge t₂ _) hc₀_pos.le hD₁_pos.le
    have hnum : |(d₁ - d₂) - (clamp01 t₁ - clamp01 t₂) * (d₁ - 1) * (d₂ - 1)| ≤
        (L_F' * K_G + M_Fp1 ^ 2) * (|t₁ - t₂| + |y₁ - y₂|) := by
      have hd12 : |d₁ - d₂| ≤ L_F' * K_G * (|t₁ - t₂| + |y₁ - y₂|) :=
        (hL_F' _ _).trans ((mul_le_mul_of_nonneg_left (hG_lip' t₁ t₂ y₁ y₂) hLF'_nn).trans_eq
          (by ring))
      have hprod : |(clamp01 t₁ - clamp01 t₂) * (d₁ - 1) * (d₂ - 1)| ≤ M_Fp1 ^ 2 * |t₁ - t₂| := by
        rw [abs_mul, abs_mul, sq]
        have hm1 : |d₁ - 1| ≤ M_Fp1 := by simpa using hMFp1 (G_iso t₁ y₁)
        have hm2 : |d₂ - 1| ≤ M_Fp1 := by simpa using hMFp1 (G_iso t₂ y₂)
        have hcl := abs_clamp01_sub_le t₁ t₂
        calc |clamp01 t₁ - clamp01 t₂| * |d₁ - 1| * |d₂ - 1|
          _ ≤ |t₁ - t₂| * M_Fp1 * M_Fp1 :=
              mul_le_mul (mul_le_mul hcl hm1 (abs_nonneg _) (abs_nonneg _)) hm2
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) hMFp1_nn)
          _ = M_Fp1 * M_Fp1 * |t₁ - t₂| := by ring
      have htri' := abs_add_le (d₁ - d₂) (-((clamp01 t₁ - clamp01 t₂) * (d₁ - 1) * (d₂ - 1)))
      rw [abs_neg, ← sub_eq_add_neg] at htri'
      have hK_nn : 0 ≤ L_F' * K_G := by dsimp [K_G]; positivity
      have ht : 0 ≤ |t₁ - t₂| := abs_nonneg _; have hy : 0 ≤ |y₁ - y₂| := abs_nonneg _
      have hm_nn : 0 ≤ M_Fp1 ^ 2 := sq_nonneg _
      nlinarith
    exact (div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc₀_pos) hden).trans
      ((div_le_div_of_nonneg_right hnum (sq_nonneg c₀)).trans_eq (by dsimp [K_dv]; ring))
  have hKv_nn : 0 ≤ K_v := by dsimp [K_v, K_G]; positivity
  have hKdv_nn : 0 ≤ K_dv := by dsimp [K_dv, K_G]; positivity
  have hchain_err (M : ℕ) (x : ℝ) : ∀ k ≤ M + 1,
      |isoChainLift v (M + 1) k x - F_iso ((k : ℝ) / ((M + 1 : ℕ) : ℝ)) x| ≤
        K_v * Real.exp (2 * K_v) * (1 / ((M + 1 : ℕ) : ℝ)) := by
    set N := M + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    set h := 1 / (N : ℝ)
    have hh_pos : 0 < h := by positivity
    intro k hk
    have hu_gr := discrete_gronwall_zero'
      (u := fun j ↦ |isoChainLift v N j x - F_iso ((j : ℝ) / (N : ℝ)) x|)
      (a := K_v * h) (b := K_v * h ^ 2 * Real.exp (K_v * h))
      (by simp [isoChainLift, F_iso, clamp01])
      (mul_nonneg hKv_nn hh_pos.le) (by positivity) N (fun j hj ↦ by
        set tk := (j : ℝ) / (N : ℝ)
        set xj := isoChainLift v N j x
        have htk_sub (s : ℝ) (hs : s ∈ Icc (0 : ℝ) h) : tk + s ∈ Icc (0 : ℝ) 1 := by
          have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
          refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg j) hN_pos.le) hs.1, ?_⟩
          have : (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ 1 := by
            rw [← add_div, div_le_one hN_pos]; exact hj1
          linarith [hs.2]
        have hF_deriv : ∀ s ∈ Icc (0 : ℝ) h,
            HasDerivWithinAt (fun r ↦ F_iso (tk + r) x) (v (tk + s) (F_iso (tk + s) x))
              (Icc 0 h) s := fun s hs ↦ by
          have hlin : HasDerivAt (fun r : ℝ ↦ x + (tk + r) * (F x - x)) (F x - x) s := by
            simpa using (((hasDerivAt_id s).const_add tk).mul_const (F x - x)).const_add x
          have hcongr : EqOn (fun r ↦ F_iso (tk + r) x)
              (fun r ↦ x + (tk + r) * (F x - x)) (Icc 0 h) := fun r hr ↦ by
            dsimp [F_iso]; rw [clamp01_of_mem (htk_sub r hr)]
          rw [show v (tk + s) (F_iso (tk + s) x) = F x - x by dsimp [v]; rw [hGF (tk + s) x]]
          exact hlin.hasDerivWithinAt.congr hcongr (hcongr hs)
        have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
          (f := fun s ↦ autFlowLift (v tk) s xj - F_iso (tk + s) x)
          (f' := fun s ↦ v tk (autFlowLift (v tk) s xj) - v (tk + s) (F_iso (tk + s) x))
          (a := 0) (b := h) (t₀ := 0) (δ := |xj - F_iso tk x|) (K := K_v) (ε := K_v * h)
          ⟨le_rfl, hh_pos.le⟩
          (fun s hs ↦ ((hasDerivAt_autFlowLift_time (hv tk) s xj).hasDerivWithinAt).sub
            (hF_deriv s hs))
          (by simp [autFlowLift_zero, Real.norm_eq_abs])
          (fun s hs ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs]
            refine (hv_lip tk (tk + s) _ _).trans ?_
            have hs_abs : |tk - (tk + s)| ≤ h := by
              rw [show tk - (tk + s) = -s by ring, abs_neg, abs_of_nonneg hs.1]; exact hs.2
            nlinarith [hKv_nn]) h ⟨hh_pos.le, le_rfl⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh_pos,
          show tk + h = ((j + 1 : ℕ) : ℝ) / (N : ℝ) by dsimp [tk, h]; push_cast; ring] at hgr
        refine hgr.trans ?_
        have hdecomp : gronwallBound |xj - F_iso tk x| K_v (K_v * h) h =
            Real.exp (K_v * h) * |xj - F_iso tk x| + gronwallBound 0 K_v (K_v * h) h := by
          unfold gronwallBound; split_ifs with h0 <;> [simp [h0]; ring]
        rw [hdecomp]
        exact add_le_add_right (TauCeti.gronwallBound_zero_le_mul_exp hKv_nn
          (mul_nonneg hKv_nn hh_pos.le) |>.trans_eq (by ring)) _) k hk
    have hkh : (k : ℝ) * h ≤ 1 := by
      dsimp [h]; rw [mul_one_div, div_le_one hN_pos]; exact Nat.cast_le.mpr hk
    have hh1 : h ≤ 1 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos M
      exact (div_le_one hN_pos).mpr h1N
    have hexp_le : Real.exp (K_v * h) * Real.exp ((k : ℝ) * (K_v * h)) ≤ Real.exp (2 * K_v) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hKv_nn])
    refine hu_gr.trans ?_
    calc (k : ℝ) * (K_v * h ^ 2 * Real.exp (K_v * h)) * Real.exp ((k : ℝ) * (K_v * h))
      _ = ((k : ℝ) * h) * (K_v * h) * (Real.exp (K_v * h) * Real.exp ((k : ℝ) * (K_v * h))) := by
          ring
      _ ≤ 1 * (K_v * h) * Real.exp (2 * K_v) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hkh (mul_nonneg hKv_nn hh_pos.le))
            hexp_le (by positivity) (mul_nonneg zero_le_one (mul_nonneg hKv_nn hh_pos.le))
      _ = K_v * Real.exp (2 * K_v) * h := by ring
  have hlog_eq (x : ℝ) :
      ∫ t in (0 : ℝ)..1, (deriv F x - 1) * (1 - t + t * deriv F x)⁻¹ = Real.log (deriv F x) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u ↦ Real.log (1 - u + u * deriv F x))
        ((deriv F x - 1) * (1 - t + t * deriv F x)⁻¹) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hpos_t : 1 - t + t * deriv F x ≠ 0 := by
        have := hF_iso_pos t x; rw [clamp01_of_mem ht] at this; exact this.ne'
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u + u * deriv F x) (deriv F x - 1) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_id t).mul_const (deriv F x))).congr_deriv (by ring)
      exact (hlin.log hpos_t).congr_deriv (by ring)
    have hcont : ContinuousOn (fun t : ℝ ↦ (deriv F x - 1) * (1 - t + t * deriv F x)⁻¹)
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      refine continuousOn_const.mul (ContinuousOn.inv₀ ?_ fun t ht ↦ ?_)
      · exact (continuousOn_const.sub continuousOn_id).add
          (continuousOn_id.mul continuousOn_const)
      · have := hF_iso_pos t x; rw [clamp01_of_mem ht] at this; exact this.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    simp
  have hsum_adj (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (N : ℕ) (hN : 0 < N) :
      ∀ k ≤ N, ∫ t in (0 : ℝ)..((k : ℝ) * (1 / (N : ℝ))), g t =
        ∑ j ∈ Finset.range k,
          ∫ s in (0 : ℝ)..(1 / (N : ℝ)), g ((j : ℝ) / (N : ℝ) + s) := by
    set h := 1 / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hsub1 : uIcc (0 : ℝ) ((k : ℝ) * h) ⊆ Icc 0 1 := by
        rw [uIcc_of_le (by positivity)]
        refine fun u hu ↦ ⟨hu.1, hu.2.trans ?_⟩
        dsimp [h]; rw [mul_one_div, div_le_one hN_pos]; exact Nat.cast_le.mpr hk_le
      have hsub2 : uIcc ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) ⊆ Icc 0 1 := by
        rw [uIcc_of_le (by push_cast; nlinarith [(by positivity : 0 < h)])]
        refine fun u hu ↦ ⟨(by positivity : (0 : ℝ) ≤ (k : ℝ) * h).trans hu.1, hu.2.trans ?_⟩
        dsimp [h]; rw [mul_one_div, div_le_one hN_pos]; exact Nat.cast_le.mpr hk
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg.mono hsub1).intervalIntegrable (hg.mono hsub2).intervalIntegrable,
        ih hk_le, Finset.sum_range_succ]
      congr 1
      have hshift := intervalIntegral.integral_comp_add_left g ((k : ℝ) / (N : ℝ))
        (a := 0) (b := h)
      rw [add_zero, show (k : ℝ) / (N : ℝ) + h = ((k + 1 : ℕ) : ℝ) * h by
        dsimp [h]; push_cast; ring] at hshift
      conv_rhs at hshift => rw [show (k : ℝ) / (N : ℝ) = (k : ℝ) * h by dsimp [h]; ring]
      exact hshift.symm
  set C_C0 := K_v * Real.exp (2 * K_v)
  have hC_C0_nn : 0 ≤ C_C0 := mul_nonneg hKv_nn (Real.exp_pos _).le
  set C_log := K_dv * (1 + 2 * B₀ + C_C0)
  have hC_log_nn : 0 ≤ C_log :=
    mul_nonneg hKdv_nn
      (add_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two hB₀_nn)) hC_C0_nn)
  set B_log := max |Real.log c₀| |Real.log (max M_F 1)|
  have hlog_bnd (x : ℝ) : |Real.log (deriv F x)| ≤ B_log := by
    have hlo : Real.log c₀ ≤ Real.log (deriv F x) :=
      Real.log_le_log hc₀_pos ((min_le_right _ _).trans (hc_le x))
    have hhi : Real.log (deriv F x) ≤ Real.log (max M_F 1) :=
      Real.log_le_log (hF_pos x) ((hM_le x).trans (le_max_left _ _))
    rw [abs_le]
    exact ⟨by linarith [le_max_left |Real.log c₀| |Real.log (max M_F 1)|,
      le_abs_self (Real.log c₀), neg_le_abs (Real.log c₀)],
      by linarith [le_max_right |Real.log c₀| |Real.log (max M_F 1)|,
      le_abs_self (Real.log (max M_F 1))]⟩
  have hC0_conv : TendstoUniformlyOn (fun M ↦ isoChainLift v (M + 1) (M + 1)) F
      atTop (Icc 0 (2 * Real.pi)) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have h0 : Tendsto (fun M : ℕ ↦ C_C0 * (((M : ℝ) + 1)⁻¹)) atTop (𝓝 (C_C0 * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [mul_zero] at h0
    filter_upwards [(Metric.tendsto_nhds.mp h0) ε hε] with M hM x _
    have hb := hchain_err M x (M + 1) le_rfl
    have hF1 : F_iso (((M + 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) x = F x := by
      rw [div_self (by positivity)]; dsimp [F_iso]; rw [clamp01_of_mem ⟨zero_le_one, le_rfl⟩]; ring
    rw [hF1] at hb
    rw [Real.dist_eq, abs_sub_comm]
    have hnn : 0 ≤ C_C0 * (((M : ℝ) + 1)⁻¹) := mul_nonneg hC_C0_nn (by positivity)
    have hM' : C_C0 * (1 / ((M + 1 : ℕ) : ℝ)) < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hM
      simpa [one_div] using hM
    exact hb.trans_lt hM'
  have hC1_conv : TendstoUniformlyOn (fun M ↦ deriv (isoChainLift v (M + 1) (M + 1))) (deriv F)
      atTop (Icc 0 (2 * Real.pi)) := by
    set D_seq : ℕ → ℝ := fun M ↦ Real.exp (B_log + 1) * (C_log * (((M : ℝ) + 1)⁻¹))
    have hlog_seq_zero : Tendsto (fun M : ℕ ↦ C_log * (((M : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_log)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hD_zero : Tendsto D_seq atTop (𝓝 0) := by
      simpa [D_seq] using tendsto_const_nhds.mul hlog_seq_zero
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hlog_seq_zero) 1 one_pos,
      (Metric.tendsto_nhds.mp hD_zero) ε hε] with M hM1 hMε x _
    set N := M + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    set h := 1 / (N : ℝ)
    have hh_pos : 0 < h := by positivity
    let g_int : ℝ → ℝ := fun t ↦ (deriv F x - 1) * (1 - t + t * deriv F x)⁻¹
    have hg_cont : ContinuousOn g_int (Icc 0 1) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀
        ((continuousOn_const.sub continuousOn_id).add (continuousOn_id.mul continuousOn_const))
        fun t ht ↦ ?_)
      have := hF_iso_pos t x; rw [clamp01_of_mem ht] at this; exact this.ne'
    have hlogF_sum : Real.log (deriv F x) =
        ∑ j ∈ Finset.range N, ∫ s in (0 : ℝ)..h, g_int ((j : ℝ) / (N : ℝ) + s) := by
      rw [← hlog_eq x]
      have hs := hsum_adj g_int hg_cont N (Nat.succ_pos M) N le_rfl
      dsimp [h] at hs ⊢
      rwa [mul_one_div, div_self hN_pos.ne'] at hs
    set S_N := ∑ j ∈ Finset.range N,
      ∫ s in (0 : ℝ)..h,
        deriv (v ((j : ℝ) / (N : ℝ))) (autFlowLift (v ((j : ℝ) / (N : ℝ))) s (isoChainLift v N j x))
    have hSN_diff : |S_N - Real.log (deriv F x)| ≤ C_log * (((M : ℝ) + 1)⁻¹) := by
      rw [hlogF_sum, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (j : ℕ) (hj : j ∈ Finset.range N) :
          |(∫ s in (0 : ℝ)..h, deriv (v ((j : ℝ) / (N : ℝ)))
              (autFlowLift (v ((j : ℝ) / (N : ℝ))) s (isoChainLift v N j x))) -
            (∫ s in (0 : ℝ)..h, g_int ((j : ℝ) / (N : ℝ) + s))| ≤
          K_dv * (1 + 2 * B₀ + C_C0) * h ^ 2 := by
        set tj := (j : ℝ) / (N : ℝ)
        set xj := isoChainLift v N j x
        have hj_lt : j < N := Finset.mem_range.mp hj
        have htj_mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) h) : tj + s ∈ Icc (0 : ℝ) 1 := by
          have hj1 : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj_lt
          refine ⟨add_nonneg (div_nonneg (Nat.cast_nonneg j) hN_pos.le) hs.1, ?_⟩
          have : (j : ℝ) / (N : ℝ) + 1 / (N : ℝ) ≤ 1 := by
            rw [← add_div, div_le_one hN_pos]; exact hj1
          linarith [hs.2]
        have hi1 : IntervalIntegrable
            (fun s ↦ deriv (v tj) (autFlowLift (v tj) s xj)) volume 0 h :=
          ((contDiff_deriv_infty' (hv tj).1).continuous.comp
            ((contDiff_autFlowLift_joint (hv tj)).continuous.comp
              (continuous_id.prodMk continuous_const))).intervalIntegrable 0 h
        have hi2 : IntervalIntegrable (fun s ↦ g_int (tj + s)) volume 0 h :=
          ((hg_cont.comp (s := Icc 0 h) (continuous_const.add continuous_id).continuousOn
            (fun s hs ↦ htj_mem s hs)).mono (by rw [uIcc_of_le hh_pos.le])).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := K_dv * (1 + 2 * B₀ + C_C0) * h)
          (f := fun s ↦ deriv (v tj) (autFlowLift (v tj) s xj) - g_int (tj + s))
          (a := 0) (b := h) fun s hs ↦ by
            have hs_Icc : s ∈ Icc (0 : ℝ) h := by
              have hm := uIoc_subset_uIcc hs; rwa [uIcc_of_le hh_pos.le] at hm
            have h_g_eq : g_int (tj + s) = deriv (v (tj + s)) (F_iso (tj + s) x) := by
              rw [hv_deriv, hGF (tj + s) x, clamp01_of_mem (htj_mem s hs_Icc)]
            rw [Real.norm_eq_abs, h_g_eq]
            have hd_flow : |autFlowLift (v tj) s xj - xj| ≤ B₀ * h := by
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun r _ ↦ hasDerivAt_autFlowLift_time (hv tj) r xj)
                (((hv tj).1.continuous.comp
                  ((contDiff_autFlowLift_joint (hv tj)).continuous.comp
                    (continuous_id.prodMk continuous_const))).intervalIntegrable 0 s)
              rw [autFlowLift_zero] at hftc
              rw [← hftc]
              have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := B₀)
                (f := fun r ↦ v tj (autFlowLift (v tj) r xj)) (a := 0) (b := s) fun r _ ↦ by
                  simpa only [Real.norm_eq_abs] using hv_bnd tj _
              rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs_Icc.1] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left hs_Icc.2 hB₀_nn)
            have hd_ch : |xj - F_iso tj x| ≤ C_C0 * h := hchain_err M x j hj_lt.le
            have hd_iso : |F_iso tj x - F_iso (tj + s) x| ≤ B₀ * h := by
              dsimp [F_iso]
              rw [clamp01_of_mem (by simpa using htj_mem 0 ⟨le_rfl, hh_pos.le⟩),
                clamp01_of_mem (htj_mem s hs_Icc),
                show (x + tj * (F x - x)) - (x + (tj + s) * (F x - x)) = -(s * (F x - x)) by ring,
                abs_neg, abs_mul, abs_of_nonneg hs_Icc.1]
              exact (mul_le_mul hs_Icc.2 (by simpa only [Pi.sub_apply, id_eq] using hB₀ x)
                (abs_nonneg _) hh_pos.le).trans_eq (mul_comm _ _)
            have hd_tot : |autFlowLift (v tj) s xj - F_iso (tj + s) x| ≤ (2 * B₀ + C_C0) * h := by
              have htri := (abs_add_le
                ((autFlowLift (v tj) s xj - xj) + (xj - F_iso tj x))
                (F_iso tj x - F_iso (tj + s) x)).trans (add_le_add_left (abs_add_le _ _) _)
              have heq_t : (autFlowLift (v tj) s xj - xj) + (xj - F_iso tj x) +
                  (F_iso tj x - F_iso (tj + s) x) =
                  autFlowLift (v tj) s xj - F_iso (tj + s) x := by ring
              rw [heq_t] at htri
              linarith
            have ht_diff : |tj - (tj + s)| ≤ h := by
              rw [show tj - (tj + s) = -s by ring, abs_neg, abs_of_nonneg hs_Icc.1]
              exact hs_Icc.2
            exact (hdv_lip tj (tj + s) _ _).trans (by nlinarith [hKdv_nn])
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh_pos] at hb
        exact hb.trans_eq (by ring)
      calc ∑ j ∈ Finset.range N, _
        _ ≤ ∑ _ ∈ Finset.range N, K_dv * (1 + 2 * B₀ + C_C0) * h ^ 2 := Finset.sum_le_sum hterm
        _ = (N : ℝ) * (K_dv * (1 + 2 * B₀ + C_C0) * h ^ 2) := by simp
        _ = C_log * (((M : ℝ) + 1)⁻¹) := by
            dsimp [C_log, h, N]; push_cast; field_simp
    have hClog_nn : 0 ≤ C_log * (((M : ℝ) + 1)⁻¹) := mul_nonneg hC_log_nn (by positivity)
    have hSN_le1 : |S_N - Real.log (deriv F x)| ≤ 1 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hClog_nn] at hM1
      exact hSN_diff.trans hM1.le
    rw [deriv_isoChainLift_eq_exp_sum hv N N x,
      show deriv F x = Real.exp (Real.log (deriv F x)) from (Real.exp_log (hF_pos x)).symm,
      Real.dist_eq, abs_sub_comm]
    have hexp_est := (abs_exp_sub_exp_le' (hlog_bnd x) hSN_le1).trans
      (mul_le_mul_of_nonneg_left hSN_diff (Real.exp_pos _).le)
    have hD_lt : D_seq M < ε := by
      have hnn : 0 ≤ D_seq M := mul_nonneg (Real.exp_pos _).le hClog_nn
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hMε
    exact hexp_est.trans_lt hD_lt
  exact InGenFlowC1Closure.of_tendsto_c1
    (P_seq := fun M ↦ isoChainDiffZero hv (M + 1) (M + 1))
    (fun M ↦ inGenFlowC1Closure_isoChainDiffZero hv (M + 1) (M + 1))
    (fun M ↦ isSmoothPosLift_isoChainLift hv (M + 1) (M + 1))
    hF
    (fun M x ↦ isoChainDiffZero_coe hv (M + 1) (M + 1) x)
    (fun x ↦ hP_coe x) hC0_conv hC1_conv

/-! ### Strong $L^2(\mathbb{T}, \mathbb{C})$ Half-Density State-Transfer Corollaries -/

/-- **Sequential $L^2$ half-density convergence (`haarAddCircle`)**: for every
$P \in \mathrm{Diff}^0(\mathbb{T})$, there exists a sequence of finite controlled-generator flow
words whose unitary half-density operators converge strongly on $L^2(\mathbb{T}, \mathbb{C})$ to
`halfDensityHaarEquiv P`. -/
theorem exists_seq_genFlowWord_tendsto_halfDensityHaarEquiv (P : DiffZero) :
    ∃ W : ℕ → List (Fin 3 × ℝ),
      ∀ ψ₀ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1),
        Tendsto (fun n ↦ halfDensityHaarEquiv (genFlowWordDiffZero (W n)) ψ₀) atTop
          (𝓝 (halfDensityHaarEquiv P ψ₀)) := by
  obtain ⟨W, F, hF, hP_coe, hC0, hC1⟩ :=
    inGenFlowC1Closure_iff_exists_seq.mp (inGenFlowC1Closure_of_diffZero P)
  exact ⟨W, fun ψ₀ ↦ tendsto_halfDensityHaarEquiv_of_c1
    (fun n ↦ (isSmoothPosLift_genFlowWordLift (W n)).1.continuous) hF.1.continuous
    (fun n x ↦ genFlowWordDiffZero_coe_apply (W n) x) hP_coe hC0 hC1 ψ₀⟩

/-- **Half-density state-transfer approximation (`haarAddCircle`)**: for any
$P \in \mathrm{Diff}^0(\mathbb{T})$, any $\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$, and any
$\varepsilon > 0$, there exists a finite controlled-generator flow word `L` such that
$\|U_{\Phi_L}\psi_0 - U_P\psi_0\|_{L^2} < \varepsilon$. -/
theorem exists_genFlowWord_halfDensityHaarEquiv_approx (P : DiffZero)
    (ψ₀ : Lp ℂ 2 (AddCircle.haarAddCircle : Measure Torus1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (Fin 3 × ℝ),
      ‖halfDensityHaarEquiv (genFlowWordDiffZero L) ψ₀ - halfDensityHaarEquiv P ψ₀‖ < ε := by
  obtain ⟨W, hW⟩ := exists_seq_genFlowWord_tendsto_halfDensityHaarEquiv P
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (hW ψ₀)) ε hε).exists
  exact ⟨W n, by rwa [dist_eq_norm] at hn⟩

/-- **Sequential $L^2$ half-density convergence (`volume`)**: for every
$P \in \mathrm{Diff}^0(\mathbb{T})$, there exists a sequence of finite controlled-generator flow
words whose unitary half-density operators converge strongly on $L^2(\mathbb{T}, \mathbb{C})$
(`volume`) to `halfDensityVolEquiv P`. -/
theorem exists_seq_genFlowWord_tendsto_halfDensityVolEquiv (P : DiffZero) :
    ∃ W : ℕ → List (Fin 3 × ℝ),
      ∀ ψ₀ : Lp ℂ 2 (volume : Measure Torus1),
        Tendsto (fun n ↦ halfDensityVolEquiv (genFlowWordDiffZero (W n)) ψ₀) atTop
          (𝓝 (halfDensityVolEquiv P ψ₀)) := by
  obtain ⟨W, F, hF, hP_coe, hC0, hC1⟩ :=
    inGenFlowC1Closure_iff_exists_seq.mp (inGenFlowC1Closure_of_diffZero P)
  exact ⟨W, fun ψ₀ ↦ tendsto_halfDensityVolEquiv_of_c1
    (fun n ↦ (isSmoothPosLift_genFlowWordLift (W n)).1.continuous) hF.1.continuous
    (fun n x ↦ genFlowWordDiffZero_coe_apply (W n) x) hP_coe hC0 hC1 ψ₀⟩

/-- **Half-density state-transfer approximation (`volume`)**: for any
$P \in \mathrm{Diff}^0(\mathbb{T})$, any $\psi_0 \in L^2(\mathbb{T}, \mathbb{C})$ (`volume`), and
any $\varepsilon > 0$, there exists a finite controlled-generator flow word `L` such that
$\|U_{\Phi_L}\psi_0 - U_P\psi_0\|_{L^2} < \varepsilon$. -/
theorem exists_genFlowWord_halfDensityVolEquiv_approx (P : DiffZero)
    (ψ₀ : Lp ℂ 2 (volume : Measure Torus1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (Fin 3 × ℝ),
      ‖halfDensityVolEquiv (genFlowWordDiffZero L) ψ₀ - halfDensityVolEquiv P ψ₀‖ < ε := by
  obtain ⟨W, hW⟩ := exists_seq_genFlowWord_tendsto_halfDensityVolEquiv P
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp (hW ψ₀)) ε hε).exists
  exact ⟨W n, by rwa [dist_eq_norm] at hn⟩

end Papers.arxiv_2503_14450

end
