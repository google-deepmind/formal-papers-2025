module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungwoo Jeong, Alex Townsend, Christopher
   Wang, "Convergence of pivoted Cholesky for Lipschitz kernels", arXiv:2509.13582 (v3),
   https://arxiv.org/abs/2509.13582. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13582.SmoothKernels

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Nonconvex Counterexample to Quadratic Residual Bounds and Unit-Cube Grid Witnesses

1. **Necessity of convexity for quadratic Cholesky decay
   (`smoothKernel_nonconvex_counterexample`)**:
   counterexample on a compact, connected U-shaped domain $\Omega \subset \mathbb{R}^2$ with
   nonempty interior and a $C^2$ strictly positive definite kernel $K$ satisfying
   `IsSmoothDiagonalKernel Ω K L L₀` and $K(w, w) \ge K_{\min} > 0$, violating
   $R_1(x, x) \le \sqrt{2}(2L + L_0^2 / K_{\min})\,\mathrm{dist}(x, z_0)^2$
   (disproving the unstated-convexity literal reading of Lemma 5.2
   `\label{lem:boundedregiondiff2}`, `main.tex:491-498`, and Theorem 5.3
   `\label{thm:filldistance-squared}`, `main.tex:523-529`).
2. **Parameter-free unit-cube uniform-grid witness (`witness_unitCube_grid_bounds`)**:
   witness inhabiting every hypothesis and conclusion of both `unitCube_grid_residualSupNorm_le` and
   `unitCube_grid_residualSupNorm_quadratic_le` on `unitCube 1` with $m = 2$ and
   `RadialBasis.maternC2Kernel 1`.

## Formalization notes

* `smoothKernel_nonconvex_counterexample` witnesses that the quadratic residual bound of
  Lemma 5.2 (`\label{lem:boundedregiondiff2}`, `main.tex:491-498`) and Theorem 5.3
  (`\label{thm:filldistance-squared}`, `main.tex:523-529`) can fail on nonconvex compact connected
  domains with nonempty interior.
-/

public section

open Set Function Filter

namespace Papers.arxiv_2509_13582

noncomputable section

/-! ### 1. $C^2$ Quintic Hermite Step Function -/

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)
private def quinticStep (t : ℝ) : ℝ :=
  10 * clamp01 t ^ 3 - 15 * clamp01 t ^ 4 + 6 * clamp01 t ^ 5
private def quinticDeriv (t : ℝ) : ℝ :=
  30 * clamp01 t ^ 2 - 60 * clamp01 t ^ 3 + 30 * clamp01 t ^ 4
private def quinticSecondDeriv (t : ℝ) : ℝ :=
  60 * clamp01 t - 180 * clamp01 t ^ 2 + 120 * clamp01 t ^ 3

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma clamp01_le {t : ℝ} (ht : t ≤ 0) : clamp01 t = 0 :=
  max_eq_left (min_le_of_right_le ht)
private lemma clamp01_ge {t : ℝ} (ht : 1 ≤ t) : clamp01 t = 1 := by
  rw [clamp01, min_eq_left ht, max_eq_right zero_le_one]
private lemma clamp01_icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  rw [clamp01, min_eq_right ht.2, max_eq_right ht.1]

private lemma hasDerivAt_comp_clamp01 {p p' : ℝ → ℝ}
    (hp : ∀ t, HasDerivAt p (p' t) t) (hd0 : p' 0 = 0) (hd1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (fun s ↦ p (clamp01 s)) (p' (clamp01 t)) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [clamp01_le ht0.le, hd0]
    exact (hasDerivAt_const t (p 0)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht0) fun s hs ↦ by
        dsimp only; rw [clamp01_le (le_of_lt hs)])
  · rw [clamp01_le le_rfl, hd0]
    have hp0 : HasDerivAt p 0 0 := by simpa [hd0] using hp 0
    have hL : HasDerivWithinAt (fun s ↦ p (clamp01 s)) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (p 0)).hasDerivWithinAt.congr_of_mem
        (fun s hs ↦ by rw [clamp01_le hs]) (mem_Iic.mpr le_rfl)
    have hR : HasDerivWithinAt (fun s ↦ p (clamp01 s)) 0 (Ici 0) 0 :=
      (hp0.hasDerivWithinAt.congr_of_mem (fun s hs ↦ by rw [clamp01_icc hs])
        (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE zero_lt_one)
    exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [clamp01_icc ⟨ht0.le, ht1.le⟩]
      exact (hp t).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1) fun s hs ↦ by
          dsimp only; rw [clamp01_icc ⟨hs.1.le, hs.2.le⟩])
    · rw [clamp01_ge le_rfl, hd1]
      have hp1 : HasDerivAt p 0 1 := by simpa [hd1] using hp 1
      have hL : HasDerivWithinAt (fun s ↦ p (clamp01 s)) 0 (Iic 1) 1 :=
        (hp1.hasDerivWithinAt.congr_of_mem (fun s hs ↦ by rw [clamp01_icc hs])
          (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE zero_lt_one)
      have hR : HasDerivWithinAt (fun s ↦ p (clamp01 s)) 0 (Ici 1) 1 :=
        (hasDerivAt_const (1 : ℝ) (p 1)).hasDerivWithinAt.congr_of_mem
          (fun s hs ↦ by rw [clamp01_ge hs]) (mem_Ici.mpr le_rfl)
      exact (hL.union hR).hasDerivAt (by rw [Iic_union_Ici]; exact Filter.univ_mem)
    · rw [clamp01_ge ht1.le, hd1]
      exact (hasDerivAt_const t (p 1)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds ht1) fun s hs ↦ by
          dsimp only; rw [clamp01_ge (le_of_lt hs)])

private lemma hasDerivAt_quinticStep (t : ℝ) : HasDerivAt quinticStep (quinticDeriv t) t := by
  refine hasDerivAt_comp_clamp01
    (p := fun s ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
    (p' := fun s ↦ 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4)
    (fun s ↦ ?_) (by norm_num) (by norm_num) t
  convert (((hasDerivAt_pow 3 s).const_mul 10).fun_sub
    ((hasDerivAt_pow 4 s).const_mul 15)).fun_add
    ((hasDerivAt_pow 5 s).const_mul 6) using 1; ring

private lemma hasDerivAt_quinticDeriv (t : ℝ) :
    HasDerivAt quinticDeriv (quinticSecondDeriv t) t := by
  refine hasDerivAt_comp_clamp01
    (p := fun s ↦ 30 * s ^ 2 - 60 * s ^ 3 + 30 * s ^ 4)
    (p' := fun s ↦ 60 * s - 180 * s ^ 2 + 120 * s ^ 3)
    (fun s ↦ ?_) (by norm_num) (by norm_num) t
  convert (((hasDerivAt_pow 2 s).const_mul 30).fun_sub
    ((hasDerivAt_pow 3 s).const_mul 60)).fun_add
    ((hasDerivAt_pow 4 s).const_mul 30) using 1; ring

private lemma contDiff_two_quinticStep : ContDiff ℝ 2 quinticStep := by
  have hcont2 : Continuous quinticSecondDeriv := by unfold quinticSecondDeriv clamp01; fun_prop
  have hc1 : ContDiff ℝ 1 quinticDeriv :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_quinticDeriv t).differentiableAt,
      (deriv_eq hasDerivAt_quinticDeriv) ▸ hcont2⟩
  exact contDiff_succ_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_quinticStep t).differentiableAt,
    fun h ↦ by contradiction, (deriv_eq hasDerivAt_quinticStep) ▸ hc1⟩

private lemma quinticStep_nonneg_le_one (t : ℝ) : 0 ≤ quinticStep t ∧ quinticStep t ≤ 1 := by
  obtain ⟨h0, _⟩ := clamp01_mem_Icc t
  set s := clamp01 t
  have hid1 : quinticStep t = s ^ 3 * (6 * (s - 1) ^ 2 + (4 - 3 * s)) := by
    dsimp only [quinticStep]; ring
  have hid2 : 1 - quinticStep t = (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by
    dsimp only [quinticStep]; ring
  exact ⟨hid1 ▸ mul_nonneg (pow_nonneg h0 3) (by nlinarith [sq_nonneg (s - 1)]),
    sub_nonneg.mp (hid2 ▸ mul_nonneg (pow_nonneg (by linarith [(clamp01_mem_Icc t).2]) 3)
      (by positivity))⟩

private lemma abs_quinticDeriv_le (t : ℝ) : |quinticDeriv t| ≤ 2 := by
  obtain ⟨h0, h1⟩ := clamp01_mem_Icc t
  set s := clamp01 t
  have hid : quinticDeriv t = 30 * (s * (1 - s)) ^ 2 := by dsimp only [quinticDeriv]; ring
  rw [hid, abs_of_nonneg (by positivity)]
  have hp : 0 ≤ s * (1 - s) ∧ s * (1 - s) ≤ 1 / 4 :=
    ⟨mul_nonneg h0 (by linarith), by nlinarith [sq_nonneg (s - 1 / 2)]⟩
  have hsq : (s * (1 - s)) ^ 2 ≤ (1 / 4) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hp.1, abs_of_nonneg (by norm_num)]; exact hp.2)
  linarith

private lemma abs_quinticSecondDeriv_le (t : ℝ) : |quinticSecondDeriv t| ≤ 15 := by
  obtain ⟨h0, h1⟩ := clamp01_mem_Icc t
  set s := clamp01 t
  have hid : quinticSecondDeriv t = 60 * (s * (1 - s)) * (1 - 2 * s) := by
    dsimp only [quinticSecondDeriv]; ring
  rw [hid, abs_mul, abs_mul, abs_of_pos (by norm_num)]
  have hp : |s * (1 - s)| ≤ 1 / 4 := by
    rw [abs_of_nonneg (mul_nonneg h0 (by linarith))]; nlinarith [sq_nonneg (s - 1 / 2)]
  calc 60 * |s * (1 - s)| * |1 - 2 * s| ≤ 60 * (1 / 4) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
          (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
    _ = 15 := by norm_num

private lemma mvt_lip {f f' : ℝ → ℝ} {L : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ L) (a b : ℝ) : |f a - f b| ≤ L * |a - b| := by
  simpa [Real.norm_eq_abs, deriv_eq hd] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hd t).differentiableAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs, deriv_eq hd] using hb t) (mem_univ b) (mem_univ a)

/-! ### 2. Nonconvex U-Shaped Domain and Counterexample Kernel -/

private def uDomainP1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Icc (-1 : ℝ) (-1 / 200) ∧ u 1 ∈ Icc (0 : ℝ) 2}
private def uDomainP2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Icc (-1 : ℝ) 1 ∧ u 1 ∈ Icc (0 : ℝ) (1 / 4)}
private def uDomainP3 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 ∈ Icc (1 / 200 : ℝ) 1 ∧ u 1 ∈ Icc (0 : ℝ) 2}
private def uDomain : Set (EuclideanSpace ℝ (Fin 2)) := uDomainP1 ∪ uDomainP2 ∪ uDomainP3
private def r2Pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma r2Pt_zero (x y : ℝ) : r2Pt x y 0 = x := rfl
@[simp] private lemma r2Pt_one (x y : ℝ) : r2Pt x y 1 = y := rfl

private lemma isCompact_rect {a b c d : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c) (hd : d ≤ 2) :
    IsCompact {u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Icc a b ∧ u 1 ∈ Icc c d} := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨3, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith [hu.1.1, hu.1.2, hu.2.1, hu.2.2]

private lemma convex_rect (a b c d : ℝ) :
    Convex ℝ {u : EuclideanSpace ℝ (Fin 2) | u 0 ∈ Icc a b ∧ u 1 ∈ Icc c d} :=
  fun _ hu _ hv _ _ hs ht hst ↦
    ⟨convex_Icc a b hu.1 hv.1 hs ht hst, convex_Icc c d hu.2 hv.2 hs ht hst⟩

private lemma uDomain_topology :
    IsCompact uDomain ∧ IsConnected uDomain ∧ (interior uDomain).Nonempty := by
  have hp1 : r2Pt (-1 / 200) 0 ∈ uDomainP1 := by simp [uDomainP1]; norm_num
  have hp2a : r2Pt (-1 / 200) 0 ∈ uDomainP2 := by simp [uDomainP2]; norm_num
  have hp2b : r2Pt (1 / 200) 0 ∈ uDomainP2 := by simp [uDomainP2]; norm_num
  have hp3 : r2Pt (1 / 200) 0 ∈ uDomainP3 := by simp [uDomainP3]; norm_num
  have hpre : IsPreconnected uDomain :=
    ((convex_rect _ _ _ _).isPreconnected.union (r2Pt (-1 / 200) 0) hp1 hp2a
      (convex_rect _ _ _ _).isPreconnected).union (r2Pt (1 / 200) 0) (Or.inr hp2b) hp3
      (convex_rect _ _ _ _).isPreconnected
  have hint : (interior uDomain).Nonempty := by
    refine ⟨r2Pt 0 (1 / 8), mem_interior.mpr
      ⟨Metric.ball (r2Pt 0 (1 / 8)) (1 / 16), fun u hu ↦ Or.inl (Or.inr ?_),
        Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    have hc0 : |u 0| < 1 / 16 := by
      have h := PiLp.norm_apply_le (u - r2Pt 0 (1 / 8)) 0
      rw [Real.norm_eq_abs, ← dist_eq_norm] at h
      exact lt_of_le_of_lt (by simpa using h) (Metric.mem_ball.mp hu)
    have hc1 : |u 1 - 1 / 8| < 1 / 16 := by
      have h := PiLp.norm_apply_le (u - r2Pt 0 (1 / 8)) 1
      rw [Real.norm_eq_abs, ← dist_eq_norm] at h
      exact lt_of_le_of_lt (by simpa using h) (Metric.mem_ball.mp hu)
    rcases abs_lt.mp hc0 with ⟨h0a, h0b⟩; rcases abs_lt.mp hc1 with ⟨h1a, h1b⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨((isCompact_rect (by norm_num) (by norm_num) le_rfl (by norm_num)).union
      (isCompact_rect le_rfl le_rfl le_rfl (by norm_num))).union
      (isCompact_rect (by norm_num) le_rfl le_rfl (by norm_num)),
    ⟨⟨r2Pt (-1 / 200) 0, Or.inl (Or.inl hp1)⟩, hpre⟩, hint⟩

private def bumpCounterexample (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 100) * quinticStep (200 * (u 0 + 1 / 400)) * quinticStep (2 * (u 1 - 1 / 4))

private def kernelCounterexample (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + bumpCounterexample u * bumpCounterexample v +
    (1 / 10 ^ 8) * RadialBasis.gaussianKernel 1 u v

private lemma norm_sq_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma contDiff_two_bumpCounterexample : ContDiff ℝ 2 bumpCounterexample := by
  have hp0 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_const.mul
    (contDiff_two_quinticStep.comp (contDiff_const.mul (hp0.add contDiff_const)))).mul
    (contDiff_two_quinticStep.comp (contDiff_const.mul (hp1.sub contDiff_const)))

private lemma contDiff_two_kernelCounterexample :
    ContDiff ℝ 2 (Function.uncurry kernelCounterexample) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hp0 : ContDiff ℝ 2 (fun u : E ↦ u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 (fun u : E ↦ u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hg : ContDiff ℝ 2 (fun p : E × E ↦ RadialBasis.gaussianKernel (1 : ℝ) p.1 p.2) := by
    have heq : (fun p : E × E ↦ RadialBasis.gaussianKernel (1 : ℝ) p.1 p.2) =
        fun p : E × E ↦ Real.exp (-((p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2)) := by
      ext ⟨u, v⟩; rw [RadialBasis.gaussianKernel_def, norm_sq_fin_two]; ring_nf
    rw [heq]
    exact (((hp0.comp contDiff_fst).sub (hp0.comp contDiff_snd)).pow 2 |>.add
      (((hp1.comp contDiff_fst).sub (hp1.comp contDiff_snd)).pow 2)).neg.exp
  exact (contDiff_const.add
    ((contDiff_two_bumpCounterexample.comp contDiff_fst).mul
      (contDiff_two_bumpCounterexample.comp contDiff_snd))).add (contDiff_const.mul hg)

private lemma isStrictlyPosDefKernel_kernelCounterexample :
    Matrix.IsStrictlyPosDefKernel kernelCounterexample := by
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨fun x y ↦ ?_, fun N x hx c hc ↦ ?_⟩
  · dsimp only [kernelCounterexample]
    rw [mul_comm (bumpCounterexample x) (bumpCounterexample y), RadialBasis.gaussianKernel_symm]
  · have hgauss := (Matrix.isStrictlyPosDefKernel_iff.mp
      (RadialBasis.isStrictlyPosDefKernel_gaussianKernel (V := EuclideanSpace ℝ (Fin 2))
        zero_lt_one)).2 N x hx c hc
    have hsplit :
        (∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          c j * c k * kernelCounterexample (x j) (x k)) =
        (∑ j : Fin (N + 1), c j) ^ 2 +
          (∑ j : Fin (N + 1), c j * bumpCounterexample (x j)) ^ 2 +
          (1 / 10 ^ 8 : ℝ) *
            ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
              c j * c k * RadialBasis.gaussianKernel 1 (x j) (x k) := by
      simp only [kernelCounterexample, mul_add, Finset.sum_add_distrib, sq, Finset.sum_mul,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have ha : 0 ≤ (∑ j : Fin (N + 1), c j) ^ 2 := sq_nonneg _
    have hb : 0 ≤ (∑ j : Fin (N + 1), c j * bumpCounterexample (x j)) ^ 2 := sq_nonneg _
    have hc_term : 0 < (1 / 10 ^ 8 : ℝ) *
        ∑ j : Fin (N + 1), ∑ k : Fin (N + 1),
          c j * c k * RadialBasis.gaussianKernel 1 (x j) (x k) := mul_pos (by positivity) hgauss
    linarith

private lemma partialCoord_eq_of_hasDerivAt {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ g x) (j : Fin d) {val : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single j 1)) val 0) :
    partialCoord j g x = val := by
  have hg0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa using hg.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add x
  exact (hg0.comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma uDomain_separable_lip {α β : ℝ → ℝ} (c B Lβ M : ℝ) (hc : 0 ≤ c)
    (hα0 : ∀ s ≤ 0, α s = 0) (hα1 : ∀ s, 1 ≤ s → α s = 1)
    (hβ0 : ∀ s ≤ 0, β s = 0) (hβB : ∀ s, |β s| ≤ B) (hβL : ∀ a b, |β a - β b| ≤ Lβ * |a - b|)
    (hM1 : 100 * c * B ≤ M) (hM2 : 2 * c * Lβ ≤ M)
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ uDomain) (hv : v ∈ uDomain) :
    |c * α (200 * (u 0 + 1 / 400)) * β (2 * (u 1 - 1 / 4)) -
      c * α (200 * (v 0 + 1 / 400)) * β (2 * (v 1 - 1 / 4))| ≤ M * dist u v := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w ↦ c * α (200 * (w 0 + 1 / 400)) * β (2 * (w 1 - 1 / 4))
  change |g u - g v| ≤ M * dist u v
  have hg12 : ∀ w ∈ uDomainP1 ∪ uDomainP2, g w = 0 := by
    rintro w (hw1 | hw2)
    · dsimp only [g]; rw [hα0 _ (by linarith [hw1.1.2]), mul_zero, zero_mul]
    · dsimp only [g]; rw [hβ0 _ (by linarith [hw2.2.2]), mul_zero]
  have hg3 : ∀ w ∈ uDomainP3, g w = c * β (2 * (w 1 - 1 / 4)) := fun w hw ↦ by
    dsimp only [g]; rw [hα1 _ (by linarith [hw.1.1]), mul_one]
  have hM_nonneg : 0 ≤ M := (mul_nonneg (mul_nonneg (by norm_num) hc)
    ((abs_nonneg (β 0)).trans (hβB 0))).trans hM1
  have hLβ : 0 ≤ Lβ := by have h0 := hβL 0 1; norm_num at h0; exact (abs_nonneg _).trans h0
  have hstep1 : ∀ a b : EuclideanSpace ℝ (Fin 2),
      c * |β (2 * (a 1 - 1 / 4)) - β (2 * (b 1 - 1 / 4))| ≤ M * dist a b := fun a b ↦ by
    have hc1 : |a 1 - b 1| ≤ dist a b := by
      simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (a - b) 1
    have h2 : |2 * (a 1 - 1 / 4) - 2 * (b 1 - 1 / 4)| = 2 * |a 1 - b 1| := by
      rw [show 2 * (a 1 - 1 / 4) - 2 * (b 1 - 1 / 4) = 2 * (a 1 - b 1) by ring, abs_mul,
        abs_of_pos two_pos]
    calc c * |β (2 * (a 1 - 1 / 4)) - β (2 * (b 1 - 1 / 4))|
          ≤ c * (Lβ * (2 * |a 1 - b 1|)) := mul_le_mul_of_nonneg_left (h2 ▸ hβL _ _) hc
      _ = (2 * c * Lβ) * |a 1 - b 1| := by ring
      _ ≤ M * dist a b := mul_le_mul hM2 hc1 (abs_nonneg _) hM_nonneg
  have hp123 : ∀ a b, a ∈ uDomainP1 ∪ uDomainP2 → b ∈ uDomainP3 → |g a - g b| ≤ M * dist a b :=
    fun a b ha hb ↦ by
      rw [hg12 a ha, zero_sub, abs_neg, hg3 b hb, abs_mul, abs_of_nonneg hc]
      rcases ha with ha1 | ha2
      · have hgap : (1 / 100 : ℝ) ≤ dist a b := by
          have h := PiLp.norm_apply_le (a - b) 0
          rw [Real.norm_eq_abs, ← dist_eq_norm] at h
          exact (by linarith [ha1.1.2, hb.1.1, neg_abs_le (a 0 - b 0)] :
            (1 / 100 : ℝ) ≤ |a 0 - b 0|).trans (by simpa using h)
        calc c * |β (2 * (b 1 - 1 / 4))| ≤ c * B := mul_le_mul_of_nonneg_left (hβB _) hc
          _ = (100 * c * B) * (1 / 100) := by ring
          _ ≤ M * dist a b := mul_le_mul hM1 hgap (by norm_num) hM_nonneg
      · have ha_le : 2 * (a 1 - 1 / 4) ≤ 0 := by linarith [ha2.2.2]
        rw [← sub_zero (β (2 * (b 1 - 1 / 4))), ← hβ0 _ ha_le, dist_comm]
        exact hstep1 b a
  rcases hu with hu12 | hu3 <;> rcases hv with hv12 | hv3
  · rw [hg12 u hu12, hg12 v hv12, sub_self, abs_zero]; exact mul_nonneg hM_nonneg dist_nonneg
  · exact hp123 u v hu12 hv3
  · rw [abs_sub_comm, dist_comm]; exact hp123 v u hv12 hu3
  · rw [hg3 u hu3, hg3 v hv3, ← mul_sub, abs_mul, abs_of_nonneg hc]; exact hstep1 u v

private lemma abs_bumpCounterexample_le (u : EuclideanSpace ℝ (Fin 2)) :
    |bumpCounterexample u| ≤ 1 / 100 := by
  have h0 := quinticStep_nonneg_le_one (200 * (u 0 + 1 / 400))
  have h1 := quinticStep_nonneg_le_one (2 * (u 1 - 1 / 4))
  rw [bumpCounterexample, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h0.1) h1.1)]
  nlinarith [h0.1, h0.2, h1.1, h1.2]

private lemma abs_bumpCounterexample_sub_le {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ uDomain) (hv : v ∈ uDomain) :
    |bumpCounterexample u - bumpCounterexample v| ≤ dist u v := by
  simpa [bumpCounterexample] using uDomain_separable_lip (α := quinticStep) (β := quinticStep)
    (1 / 100) 1 2 1 (by norm_num)
    (fun _ hs ↦ by rw [quinticStep, clamp01_le hs]; norm_num)
    (fun _ hs ↦ by rw [quinticStep, clamp01_ge hs]; norm_num)
    (fun _ hs ↦ by rw [quinticStep, clamp01_le hs]; norm_num)
    (fun s ↦ by
      rw [abs_of_nonneg (quinticStep_nonneg_le_one s).1]; exact (quinticStep_nonneg_le_one s).2)
    (mvt_lip hasDerivAt_quinticStep abs_quinticDeriv_le) (by norm_num) (by norm_num) hu hv

private lemma partialCoord_zero_bumpCounterexample (u : EuclideanSpace ℝ (Fin 2)) :
    partialCoord 0 bumpCounterexample u =
      2 * quinticDeriv (200 * (u 0 + 1 / 400)) * quinticStep (2 * (u 1 - 1 / 4)) := by
  refine partialCoord_eq_of_hasDerivAt
    (contDiff_two_bumpCounterexample.differentiable (by decide) u) 0 ?_
  have harg : HasDerivAt (fun t : ℝ ↦ 200 * (u 0 + t + 1 / 400)) 200 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (u 0)).add_const (1 / 400 : ℝ)).const_mul 200
  have hcomp : HasDerivAt (quinticStep ∘ fun t : ℝ ↦ 200 * (u 0 + t + 1 / 400))
      (quinticDeriv (200 * (u 0 + 1 / 400)) * 200) 0 := by
    simpa using (hasDerivAt_quinticStep (200 * (u 0 + 0 + 1 / 400))).comp (0 : ℝ) harg
  convert (hcomp.const_mul (1 / 100 : ℝ)).mul_const (quinticStep (2 * (u 1 - 1 / 4))) using 1
  · ext t; simp [bumpCounterexample]
  · ring

private lemma partialCoord_one_bumpCounterexample (u : EuclideanSpace ℝ (Fin 2)) :
    partialCoord 1 bumpCounterexample u =
      (1 / 50) * quinticStep (200 * (u 0 + 1 / 400)) * quinticDeriv (2 * (u 1 - 1 / 4)) := by
  refine partialCoord_eq_of_hasDerivAt
    (contDiff_two_bumpCounterexample.differentiable (by decide) u) 1 ?_
  have harg : HasDerivAt (fun t : ℝ ↦ 2 * (u 1 + t - 1 / 4)) 2 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add (u 1)).sub_const (1 / 4 : ℝ)).const_mul 2
  have hcomp : HasDerivAt (quinticStep ∘ fun t : ℝ ↦ 2 * (u 1 + t - 1 / 4))
      (quinticDeriv (2 * (u 1 - 1 / 4)) * 2) 0 := by
    simpa using (hasDerivAt_quinticStep (2 * (u 1 + 0 - 1 / 4))).comp (0 : ℝ) harg
  convert hcomp.const_mul ((1 / 100 : ℝ) * quinticStep (200 * (u 0 + 1 / 400))) using 1
  · ext t; simp [bumpCounterexample]
  · ring

private lemma partialCoord_zero_bump_eq_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ uDomain) :
    partialCoord 0 bumpCounterexample u = 0 := by
  rw [partialCoord_zero_bumpCounterexample]
  rcases hu with (hw1 | hw2) | hw3
  · rw [quinticDeriv, clamp01_le (by linarith [hw1.1.2])]; norm_num
  · rw [quinticStep, clamp01_le (by linarith [hw2.2.2])]; norm_num
  · rw [quinticDeriv, clamp01_ge (by linarith [hw3.1.1])]; norm_num

private lemma abs_partialCoord_bump_le (j : Fin 2) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ uDomain) : |partialCoord j bumpCounterexample u| ≤ 1 / 25 := by
  fin_cases j
  · change |partialCoord 0 bumpCounterexample u| ≤ 1 / 25
    rw [partialCoord_zero_bump_eq_zero hu, abs_zero]; norm_num
  · change |partialCoord 1 bumpCounterexample u| ≤ 1 / 25
    rw [partialCoord_one_bumpCounterexample, abs_mul, abs_mul, abs_of_pos (by norm_num)]
    have hq0 := quinticStep_nonneg_le_one (200 * (u 0 + 1 / 400))
    have hq1 := abs_quinticDeriv_le (2 * (u 1 - 1 / 4))
    rw [abs_of_nonneg hq0.1]
    have hmul : quinticStep (200 * (u 0 + 1 / 400)) * |quinticDeriv (2 * (u 1 - 1 / 4))| ≤ 1 * 2 :=
      mul_le_mul hq0.2 hq1 (abs_nonneg _) zero_le_one
    linarith

private lemma abs_partialCoord_bump_sub_le (j : Fin 2) {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ uDomain) (hv : v ∈ uDomain) :
    |partialCoord j bumpCounterexample u - partialCoord j bumpCounterexample v| ≤ 4 * dist u v := by
  fin_cases j
  · change |partialCoord 0 bumpCounterexample u - partialCoord 0 bumpCounterexample v| ≤
      4 * dist u v
    rw [partialCoord_zero_bump_eq_zero hu, partialCoord_zero_bump_eq_zero hv, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) dist_nonneg
  · change |partialCoord 1 bumpCounterexample u - partialCoord 1 bumpCounterexample v| ≤
      4 * dist u v
    rw [partialCoord_one_bumpCounterexample, partialCoord_one_bumpCounterexample]
    exact uDomain_separable_lip (1 / 50) 2 15 4 (by norm_num)
      (fun _ hs ↦ by rw [quinticStep, clamp01_le hs]; norm_num)
      (fun _ hs ↦ by rw [quinticStep, clamp01_ge hs]; norm_num)
      (fun _ hs ↦ by rw [quinticDeriv, clamp01_le hs]; norm_num)
      abs_quinticDeriv_le (mvt_lip hasDerivAt_quinticDeriv abs_quinticSecondDeriv_le)
      (by norm_num) (by norm_num) hu hv

private lemma abs_gaussianKernel_sub_le (x x' y : EuclideanSpace ℝ (Fin 2)) :
    |RadialBasis.gaussianKernel (1 : ℝ) x y - RadialBasis.gaussianKernel (1 : ℝ) x' y| ≤
      dist x x' := by
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * r * Real.exp (-r ^ 2)) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-2 * r) r := by
      convert (hasDerivAt_pow 2 r).fun_neg using 1; ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-(r ^ 2))).comp r h1
  have hbound : ∀ r : ℝ, |-2 * r * Real.exp (-r ^ 2)| ≤ 1 := fun r ↦ by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
    have h1 : 2 * |r| ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (|r| - 1), sq_abs r]
    have h2 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by linarith [Real.add_one_le_exp (r ^ 2)]
    calc 2 * |r| * Real.exp (-r ^ 2) ≤ Real.exp (r ^ 2) * Real.exp (-r ^ 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmvt := mvt_lip hderiv hbound ‖x - y‖ ‖x' - y‖
  rw [one_mul] at hmvt
  rw [RadialBasis.gaussianKernel_def, RadialBasis.gaussianKernel_def]
  simp only [neg_mul, one_mul]
  exact hmvt.trans (by simpa [dist_eq_norm] using abs_norm_sub_norm_le (x - y) (x' - y))

private lemma differentiable_gaussianKernel_first (y : EuclideanSpace ℝ (Fin 2)) :
    Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦
      RadialBasis.gaussianKernel (1 : ℝ) u y) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ RadialBasis.gaussianKernel (1 : ℝ) u y) =
      fun u ↦ Real.exp (-((u 0 - y 0) ^ 2 + (u 1 - y 1) ^ 2)) := by
    ext u; rw [RadialBasis.gaussianKernel_def, norm_sq_fin_two]; ring_nf
  rw [heq]
  have hp0 : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable
  have hp1 : Differentiable ℝ (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable
  fun_prop

private lemma partialFirst_gaussianKernel_eq (j : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    partialFirst j (RadialBasis.gaussianKernel 1) x y =
      -2 * (x j - y j) * Real.exp (-‖x - y‖ ^ 2) := by
  rw [partialFirst_def]
  refine partialCoord_eq_of_hasDerivAt (differentiable_gaussianKernel_first y x) j ?_
  have hnorm : ∀ t : ℝ, ‖x + t • EuclideanSpace.single j 1 - y‖ ^ 2 =
      t ^ 2 + 2 * (x j - y j) * t + ‖x - y‖ ^ 2 := by
    intro t; rw [norm_sq_fin_two, norm_sq_fin_two]
    fin_cases j <;> · simp; ring
  have hlin : (fun t : ℝ ↦ RadialBasis.gaussianKernel (1 : ℝ)
      (x + t • EuclideanSpace.single j 1) y) =
      Real.exp ∘ fun t : ℝ ↦ -(t ^ 2 + 2 * (x j - y j) * t + ‖x - y‖ ^ 2) := by
    ext t; rw [RadialBasis.gaussianKernel_def, hnorm]; simp
  rw [hlin]
  have hdarg : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 2 * (x j - y j) * t + ‖x - y‖ ^ 2))
      (-2 * (x j - y j)) 0 := by
    have h1 := hasDerivAt_pow 2 (0 : ℝ)
    have h2 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * (x j - y j))
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2 * (x j - y j) * t + ‖x - y‖ ^ 2)
        ((2 : ℝ) * 0 ^ (2 - 1) + 2 * (x j - y j) * 1) 0 :=
      (h1.fun_add h2).add_const (‖x - y‖ ^ 2)
    convert h3.fun_neg using 1; ring
  have hexp := (Real.hasDerivAt_exp (-(0 ^ 2 + 2 * (x j - y j) * 0 + ‖x - y‖ ^ 2))).comp
    (0 : ℝ) hdarg
  convert hexp using 1; ring

private lemma abs_partialFirst_gaussianKernel_le (j : Fin 2)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    |partialFirst j (RadialBasis.gaussianKernel 1) x y| ≤ 2 * dist x y := by
  rw [partialFirst_gaussianKernel_eq, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-‖x - y‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hc : |x j - y j| ≤ dist x y := by
    simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) j
  calc 2 * |x j - y j| * Real.exp (-‖x - y‖ ^ 2) ≤ 2 * dist x y * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc two_pos.le) hexp (Real.exp_pos _).le
          (mul_nonneg two_pos.le dist_nonneg)
    _ = 2 * dist x y := mul_one _

private lemma isSmoothDiagonalKernel_kernelCounterexample :
    IsSmoothDiagonalKernel uDomain kernelCounterexample (1 / 20) (1 / 50) := by
  have hdiff : ∀ x y : EuclideanSpace ℝ (Fin 2),
      DifferentiableAt ℝ (Function.uncurry kernelCounterexample) (x, y) := fun x y ↦
    contDiff_two_kernelCounterexample.differentiable (by decide) (x, y)
  have hpf_eq : ∀ j : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
      partialFirst j kernelCounterexample x y =
        partialCoord j bumpCounterexample x * bumpCounterexample y +
          (1 / 10 ^ 8) * partialFirst j (RadialBasis.gaussianKernel 1) x y := by
    intro j x y
    have hf1 : DifferentiableAt ℝ (fun u ↦ kernelCounterexample u y) x :=
      DifferentiableAt.comp (x := x) (g := Function.uncurry kernelCounterexample)
        (f := fun u ↦ (u, y)) (hdiff x y) (differentiableAt_id.prodMk (differentiableAt_const y))
    rw [partialFirst_def]
    refine partialCoord_eq_of_hasDerivAt hf1 j ?_
    have hb0 : HasFDerivAt bumpCounterexample (fderiv ℝ bumpCounterexample x)
        (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
      simpa using (contDiff_two_bumpCounterexample.differentiable (by decide) x).hasFDerivAt
    have hg0 : HasFDerivAt (fun u ↦ RadialBasis.gaussianKernel (1 : ℝ) u y)
        (fderiv ℝ (fun u ↦ RadialBasis.gaussianKernel (1 : ℝ) u y) x)
        (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
      simpa using (differentiable_gaussianKernel_first y x).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j 1)
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j 1)).const_add x
    convert (((hb0.comp_hasDerivAt (0 : ℝ) hline).mul_const (bumpCounterexample y)).add
      ((hg0.comp_hasDerivAt (0 : ℝ) hline).const_mul (1 / 10 ^ 8 : ℝ))).const_add 1 using 1
    · ext t; dsimp only [kernelCounterexample, Pi.add_apply, Function.comp_def]; ring
    · rfl
  have hps_eq : ∀ j : Fin 2, ∀ x y : EuclideanSpace ℝ (Fin 2),
      partialSecond j kernelCounterexample x y = partialFirst j kernelCounterexample y x := by
    intro j x y
    have hsymm : (fun v ↦ kernelCounterexample x v) = fun v ↦ kernelCounterexample v x :=
      funext fun v ↦ isStrictlyPosDefKernel_kernelCounterexample.symm x v
    rw [partialSecond_def, hsymm, partialFirst_def]
  have hpf0 : ∀ j : Fin 2, ∀ x : EuclideanSpace ℝ (Fin 2),
      partialFirst j (RadialBasis.gaussianKernel 1) x x = 0 := fun j x ↦ by
    simp [partialFirst_gaussianKernel_eq]
  refine ⟨⟨by norm_num, fun j x hx y hy ↦ ?_⟩, ⟨by norm_num, fun x hx x' hx' y _ ↦ ?_⟩,
    fun x _ y _ ↦ hdiff x y⟩
  · have hd_nonneg : 0 ≤ dist x y := dist_nonneg
    constructor
    · rw [hpf_eq j x y, hpf_eq j x x, hpf0 j x]
      have hid : partialCoord j bumpCounterexample x * bumpCounterexample y +
          (1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) x y -
          (partialCoord j bumpCounterexample x * bumpCounterexample x + (1 / 10 ^ 8 : ℝ) * 0) =
          partialCoord j bumpCounterexample x * (bumpCounterexample y - bumpCounterexample x) +
            (1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) x y := by ring
      rw [hid]
      have h1 : |partialCoord j bumpCounterexample x *
          (bumpCounterexample y - bumpCounterexample x)| ≤ (1 / 25) * dist x y := by
        rw [abs_mul, dist_comm x y]
        exact mul_le_mul (abs_partialCoord_bump_le j hx) (abs_bumpCounterexample_sub_le hy hx)
          (abs_nonneg _) (by norm_num)
      have h2 : |(1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) x y| ≤
          (1 / 10 ^ 8 : ℝ) * (2 * dist x y) := by
        rw [abs_mul, abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left (abs_partialFirst_gaussianKernel_le j x y) (by norm_num)
      linarith [abs_add_le
        (partialCoord j bumpCounterexample x * (bumpCounterexample y - bumpCounterexample x))
        ((1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) x y)]
    · rw [hps_eq j x y, hps_eq j x x, hpf_eq j y x, hpf_eq j x x, hpf0 j x]
      have hid : partialCoord j bumpCounterexample y * bumpCounterexample x +
          (1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) y x -
          (partialCoord j bumpCounterexample x * bumpCounterexample x + (1 / 10 ^ 8 : ℝ) * 0) =
          bumpCounterexample x *
            (partialCoord j bumpCounterexample y - partialCoord j bumpCounterexample x) +
            (1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) y x := by ring
      rw [hid]
      have h1 : |bumpCounterexample x *
          (partialCoord j bumpCounterexample y - partialCoord j bumpCounterexample x)| ≤
          (1 / 25) * dist x y := by
        rw [abs_mul, dist_comm x y]
        calc |bumpCounterexample x| *
              |partialCoord j bumpCounterexample y - partialCoord j bumpCounterexample x|
            ≤ (1 / 100 : ℝ) * (4 * dist y x) :=
              mul_le_mul (abs_bumpCounterexample_le x)
                (abs_partialCoord_bump_sub_le j hy hx) (abs_nonneg _) (by norm_num)
          _ = (1 / 25 : ℝ) * dist y x := by ring
      have h2 : |(1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) y x| ≤
          (1 / 10 ^ 8 : ℝ) * (2 * dist x y) := by
        rw [abs_mul, abs_of_pos (by norm_num), dist_comm x y]
        exact mul_le_mul_of_nonneg_left (abs_partialFirst_gaussianKernel_le j y x) (by norm_num)
      linarith [abs_add_le
        (bumpCounterexample x *
          (partialCoord j bumpCounterexample y - partialCoord j bumpCounterexample x))
        ((1 / 10 ^ 8 : ℝ) * partialFirst j (RadialBasis.gaussianKernel 1) y x)]
  · have hd_nonneg : 0 ≤ dist x x' := dist_nonneg
    have hid : kernelCounterexample x y - kernelCounterexample x' y =
        (bumpCounterexample x - bumpCounterexample x') * bumpCounterexample y +
          (1 / 10 ^ 8 : ℝ) *
            (RadialBasis.gaussianKernel 1 x y - RadialBasis.gaussianKernel 1 x' y) := by
      dsimp only [kernelCounterexample]; ring
    rw [hid]
    have h1 : |(bumpCounterexample x - bumpCounterexample x') * bumpCounterexample y| ≤
        (1 / 100 : ℝ) * dist x x' := by
      rw [abs_mul]
      calc |bumpCounterexample x - bumpCounterexample x'| * |bumpCounterexample y|
            ≤ dist x x' * (1 / 100 : ℝ) :=
              mul_le_mul (abs_bumpCounterexample_sub_le hx hx')
                (abs_bumpCounterexample_le y) (abs_nonneg _) dist_nonneg
        _ = (1 / 100 : ℝ) * dist x x' := by ring
    have h2 : |(1 / 10 ^ 8 : ℝ) *
        (RadialBasis.gaussianKernel 1 x y - RadialBasis.gaussianKernel 1 x' y)| ≤
        (1 / 10 ^ 8 : ℝ) * dist x x' := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (abs_gaussianKernel_sub_le x x' y) (by norm_num)
    linarith [abs_add_le
      ((bumpCounterexample x - bumpCounterexample x') * bumpCounterexample y)
      ((1 / 10 ^ 8 : ℝ) *
        (RadialBasis.gaussianKernel 1 x y - RadialBasis.gaussianKernel 1 x' y))]

/-- **Counterexample to unstated-convexity quadratic residual decay
(`\label{lem:boundedregiondiff2}`, `main.tex:491-498`; `\label{thm:filldistance-squared}`,
`main.tex:523-529`)**:
on a nonconvex compact connected domain $\Omega \subset \mathbb{R}^2$ with nonempty interior, a
globally $C^2$, strictly positive definite kernel $K$ with `IsSmoothDiagonalKernel Ω K L L₀` and
$K(w, w) \ge K_{\min} > 0$ can violate
$R_1(x, x) \le \sqrt{2}(2L + L_0^2 / K_{\min})\,\mathrm{dist}(x, z_0)^2$. -/
theorem smoothKernel_nonconvex_counterexample :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (L L₀ Kmin : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      IsCompact Ω ∧ IsConnected Ω ∧ (interior Ω).Nonempty ∧
        ContDiff ℝ 2 (Function.uncurry K) ∧
        Matrix.IsStrictlyPosDefKernel K ∧
        0 < Kmin ∧ (∀ w ∈ Ω, Kmin ≤ K w w) ∧
        IsSmoothDiagonalKernel Ω K L L₀ ∧
        z 0 ∈ Ω ∧ x ∈ Ω ∧
        Real.sqrt 2 * (2 * L + L₀ ^ 2 / Kmin) * dist x (z 0) ^ 2 <
          choleskyResidual K z 1 x x := by
  obtain ⟨hcomp, hconn, hint⟩ := uDomain_topology
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ r2Pt (-1 / 200) 1
  let x : EuclideanSpace ℝ (Fin 2) := r2Pt (1 / 200) 1
  have hz0_p1 : z 0 ∈ uDomainP1 := by simp [z, uDomainP1]; norm_num
  have hx_p3 : x ∈ uDomainP3 := by simp [x, uDomainP3]; norm_num
  have hKmin : ∀ w ∈ uDomain, (1 : ℝ) ≤ kernelCounterexample w w := fun w _ ↦ by
    simp only [kernelCounterexample, RadialBasis.gaussianKernel_self]
    linarith [mul_self_nonneg (bumpCounterexample w)]
  have hbump_z0 : bumpCounterexample (z 0) = 0 := by
    rw [bumpCounterexample, quinticStep, clamp01_le (by simp [z]; norm_num)]; norm_num
  have hbump_x : bumpCounterexample x = 1 / 100 := by
    have h0 : clamp01 (200 * (x 0 + 1 / 400)) = 1 := clamp01_ge (by simp [x]; norm_num)
    have h1 : clamp01 (2 * (x 1 - 1 / 4)) = 1 := clamp01_ge (by simp [x]; norm_num)
    rw [bumpCounterexample, quinticStep, quinticStep, h0, h1]; norm_num
  have hKzz : kernelCounterexample (z 0) (z 0) = 1 + 1 / 10 ^ 8 := by
    simp [kernelCounterexample, hbump_z0, RadialBasis.gaussianKernel_self]
  have hKxx : kernelCounterexample x x = 1 + 1 / 10000 + 1 / 10 ^ 8 := by
    simp [kernelCounterexample, hbump_x, RadialBasis.gaussianKernel_self]; norm_num
  have hKxz : kernelCounterexample x (z 0) =
      1 + (1 / 10 ^ 8) * RadialBasis.gaussianKernel 1 x (z 0) := by
    simp [kernelCounterexample, hbump_z0]
  have hg_pos : 0 < RadialBasis.gaussianKernel (1 : ℝ) x (z 0) := by
    rw [RadialBasis.gaussianKernel_def]; exact Real.exp_pos _
  have hg_le_one : RadialBasis.gaussianKernel (1 : ℝ) x (z 0) ≤ 1 := by
    rw [RadialBasis.gaussianKernel_def]
    exact Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x - z 0‖; linarith)
  have hquot_le :
      kernelCounterexample x (z 0) * kernelCounterexample (z 0) x /
        kernelCounterexample (z 0) (z 0) ≤ 1 + 1 / 10 ^ 8 := by
    rw [isStrictlyPosDefKernel_kernelCounterexample.symm (z 0) x, hKzz, ← sq]
    have hsq : kernelCounterexample x (z 0) ^ 2 ≤ (1 + 1 / 10 ^ 8 : ℝ) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (by rw [hKxz]; positivity), abs_of_pos (by positivity)]
        rw [hKxz]; linarith)
    calc kernelCounterexample x (z 0) ^ 2 / (1 + 1 / 10 ^ 8 : ℝ)
          ≤ (1 + 1 / 10 ^ 8 : ℝ) ^ 2 / (1 + 1 / 10 ^ 8 : ℝ) :=
            div_le_div_of_nonneg_right hsq (by positivity)
      _ = 1 + 1 / 10 ^ 8 := by norm_num
  have hres_ge : (1 / 10000 : ℝ) ≤ choleskyResidual kernelCounterexample z 1 x x := by
    rw [choleskyResidual_succ, choleskyResidual_zero, hKxx]; linarith
  have hdist_sq : dist x (z 0) ^ 2 = 1 / 10000 := by
    rw [dist_eq_norm, norm_sq_fin_two]; simp [x, z]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hupper_lt :
      Real.sqrt 2 * (2 * (1 / 20 : ℝ) + (1 / 50 : ℝ) ^ 2 / 1) * dist x (z 0) ^ 2 < 1 / 10000 := by
    rw [hdist_sq]; nlinarith
  exact ⟨uDomain, kernelCounterexample, 1 / 20, 1 / 50, 1, z, x, hcomp, hconn, hint,
    contDiff_two_kernelCounterexample, isStrictlyPosDefKernel_kernelCounterexample,
    zero_lt_one, hKmin, isSmoothDiagonalKernel_kernelCounterexample,
    Or.inl (Or.inl hz0_p1), Or.inr hx_p3, lt_of_lt_of_le hupper_lt hres_ge⟩

/-! ### 3. Parameter-Free Witness for Unit-Cube Uniform Grid Bounds -/

private lemma isSmoothDiagonalKernel_unitCube_of_contDiff_two {d : ℕ}
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ContDiff ℝ 2 (Function.uncurry K)) :
    ∃ L > 0, ∃ L₀ > 0, IsSmoothDiagonalKernel (unitCube d) K L L₀ := by
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := unitCube d
  have hB_conv : Convex ℝ B := fun _ hx _ hy _ _ ha hb hab j ↦
    convex_Icc (0 : ℝ) 1 (hx j) (hy j) ha hb hab
  have hBB_comp : IsCompact (B ×ˢ B) := (isCompact_unitCube d).prod (isCompact_unitCube d)
  have hBB_ne : (B ×ˢ B).Nonempty := (unitCube_nonempty d).prod (unitCube_nonempty d)
  have hBB_conv : Convex ℝ (B ×ˢ B) := hB_conv.prod hB_conv
  let F : E × E → ℝ := Function.uncurry K
  have hF_diff : Differentiable ℝ F := hC2.differentiable (by decide)
  have hfderiv_c1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_univ).mp hC2.contDiffOn).2.2
  obtain ⟨p₀, _, hp₀_max⟩ :=
    hBB_comp.exists_isMaxOn hBB_ne hfderiv_c1.continuous.continuousOn.norm
  let M₁ : ℝ := ‖fderiv ℝ F p₀‖ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨p₁, _, hp₁_max⟩ :=
    hBB_comp.exists_isMaxOn hBB_ne (hfderiv_c1.continuous_fderiv (by decide)).continuousOn.norm
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ F) p₁‖ + 1
  have hM₂_pos : 0 < M₂ := by positivity
  have hF_lip : LipschitzOnWith (Real.toNNReal M₁) F (B ×ˢ B) :=
    hBB_conv.lipschitzOnWith_of_nnNorm_fderiv_le (fun p _ ↦ hF_diff p) fun p hp ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₁ hM₁_pos.le]
      exact (hp₀_max hp).trans (le_add_of_nonneg_right zero_le_one)
  have hfderiv_lip : LipschitzOnWith (Real.toNNReal M₂) (fderiv ℝ F) (B ×ˢ B) :=
    hBB_conv.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun p _ ↦ hfderiv_c1.differentiable (by decide) p) fun p hp ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M₂ hM₂_pos.le]
      exact (hp₁_max hp).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨M₂, hM₂_pos, M₁, hM₁_pos,
    ⟨hM₂_pos, fun j x hx y hy ↦ ?_⟩, ⟨hM₁_pos, fun x hx x' hx' y hy ↦ ?_⟩,
    fun x _ y _ ↦ hF_diff (x, y)⟩
  · let e : E := EuclideanSpace.single j 1
    have he_norm : ‖e‖ ≤ 1 := by
      have h1 : ‖(PiLp.single 2 j (1 : ℝ) : E)‖ = ‖(1 : ℝ)‖ :=
        PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ) j (1 : ℝ)
      change ‖(PiLp.single 2 j (1 : ℝ) : E)‖ ≤ 1
      rw [h1, norm_one]
    have hpf_eq : ∀ a b : E, partialFirst j K a b = fderiv ℝ F (a, b) (e, 0) := fun a b ↦ by
      have hid : HasFDerivAt (fun u : E ↦ (u, b))
          ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)) a :=
        (hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)
      have h1 := ((hF_diff (a, b)).hasFDerivAt.comp a hid).fderiv
      change (fderiv ℝ ((Function.uncurry K) ∘ fun u ↦ (u, b)) a) e = _
      rw [h1]; rfl
    have hps_eq : ∀ a b : E, partialSecond j K a b = fderiv ℝ F (a, b) (0, e) := fun a b ↦ by
      have hid : HasFDerivAt (fun v : E ↦ (a, v))
          ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) b :=
        (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
      have h2 := ((hF_diff (a, b)).hasFDerivAt.comp b hid).fderiv
      change (fderiv ℝ ((Function.uncurry K) ∘ fun v ↦ (a, v)) b) e = _
      rw [h2]; rfl
    have hlip : ‖fderiv ℝ F (x, y) - fderiv ℝ F (x, x)‖ ≤ M₂ * dist x y := by
      have h := hfderiv_lip.dist_le_mul (x, y) ⟨hx, hy⟩ (x, x) ⟨hx, hx⟩
      rw [Real.coe_toNNReal M₂ hM₂_pos.le, dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (by rw [Prod.dist_eq, dist_self, dist_comm, max_eq_right dist_nonneg]) hM₂_pos.le)
    constructor
    · rw [hpf_eq x y, hpf_eq x x, ← sub_apply, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hlip (by simp [Prod.norm_def, he_norm]) (norm_nonneg _)
          (mul_nonneg hM₂_pos.le dist_nonneg)).trans_eq (mul_one _)
    · rw [hps_eq x y, hps_eq x x, ← sub_apply, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hlip (by simp [Prod.norm_def, he_norm]) (norm_nonneg _)
          (mul_nonneg hM₂_pos.le dist_nonneg)).trans_eq (mul_one _)
  · have hF := hF_lip.dist_le_mul (x, y) ⟨hx, hy⟩ (x', y) ⟨hx', hy⟩
    rw [Real.coe_toNNReal M₁ hM₁_pos.le] at hF
    exact hF.trans (mul_le_mul_of_nonneg_left
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]) hM₁_pos.le)

/-- **Parameter-free witness for uniform tensor-grid bounds on `[0, 1]^1`**:
witnesses all hypotheses and conclusions of both `unitCube_grid_residualSupNorm_le` and
`unitCube_grid_residualSupNorm_quadratic_le` on `unitCube 1` with $m = 2$ and
`RadialBasis.maternC2Kernel 1`. -/
theorem witness_unitCube_grid_bounds :
    ∃ (L L₀ Kmin : ℝ) (z : ℕ → EuclideanSpace ℝ (Fin 1)),
      0 < Kmin ∧
      (∀ w ∈ unitCube 1, Kmin ≤ RadialBasis.maternC2Kernel 1 w w) ∧
      Matrix.IsStrictlyPosDefKernel
        (fun a b : unitCube 1 ↦ RadialBasis.maternC2Kernel 1 a.1 b.1) ∧
      IsDiagonalLipschitz (unitCube 1) (RadialBasis.maternC2Kernel 1) L₀ ∧
      IsSmoothDiagonalKernel (unitCube 1) (RadialBasis.maternC2Kernel 1) L L₀ ∧
      Set.InjOn z (Finset.range (2 ^ 1)) ∧
      z '' (Finset.range (2 ^ 1) : Set ℕ) = Set.range (unitCubeGridPoint 1 2) ∧
      residualSupNorm (unitCube 1)
          (choleskyResidual (RadialBasis.maternC2Kernel 1) z (2 ^ 1)) ≤
        2 * L₀ * Real.sqrt 1 * ((2 ^ 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / ((1 : ℕ) : ℝ)) ∧
      residualSupNorm (unitCube 1)
          (choleskyResidual (RadialBasis.maternC2Kernel 1) z (2 ^ 1)) ≤
        ((2 * L + L₀ ^ 2 / Kmin) / 4) * ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) *
          ((2 ^ 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / ((1 : ℕ) : ℝ)) := by
  have hK : Matrix.IsStrictlyPosDefKernel
      (fun a b : unitCube 1 ↦ RadialBasis.maternC2Kernel (1 : ℝ) a.1 b.1) :=
    (RadialBasis.isStrictlyPosDefKernel_maternC2Kernel zero_lt_one).comp_injective
      Subtype.val_injective
  obtain ⟨L, _, L₀, hL₀, hSmooth⟩ := isSmoothDiagonalKernel_unitCube_of_contDiff_two
    (RadialBasis.contDiff_maternC2Kernel 1 (V := EuclideanSpace ℝ (Fin 1)))
  have hLip : IsDiagonalLipschitz (unitCube 1) (RadialBasis.maternC2Kernel (1 : ℝ)) L₀ :=
    ⟨hL₀, fun x hx y hy ↦ by
      rw [hK.symm ⟨x, hx⟩ ⟨y, hy⟩]; exact hSmooth.2.1.2 x hx y hy x hx⟩
  have hKmin : ∀ w ∈ unitCube 1, (1 : ℝ) ≤ RadialBasis.maternC2Kernel (1 : ℝ) w w :=
    fun w _ ↦ by simp [RadialBasis.maternC2Kernel_self]
  let z : ℕ → EuclideanSpace ℝ (Fin 1)
    | 0 => unitCubeGridPoint 1 2 fun _ ↦ 0
    | _ => unitCubeGridPoint 1 2 fun _ ↦ 1
  have hinj : Set.InjOn z (Finset.range (2 ^ 1)) := by
    intro a ha b hb hab
    have hpt_ne : unitCubeGridPoint 1 2 (fun _ ↦ (0 : Fin 2)) ≠
        unitCubeGridPoint 1 2 (fun _ ↦ (1 : Fin 2)) := fun heq ↦ by
      have h0 : ((2 * ((0 : Fin 2) : ℝ) + 1) / (2 * (2 : ℝ))) =
          ((2 * ((1 : Fin 2) : ℝ) + 1) / (2 * (2 : ℝ))) :=
        congrFun (congrArg (WithLp.equiv 2 (Fin 1 → ℝ)) heq) 0
      norm_num at h0
    have ha' : a < 2 := Finset.mem_range.mp ha
    have hb' : b < 2 := Finset.mem_range.mp hb
    interval_cases a <;> interval_cases b
    · rfl
    · exact (hpt_ne hab).elim
    · exact (hpt_ne hab.symm).elim
    · rfl
  have hrange : z '' (Finset.range (2 ^ 1) : Set ℕ) = Set.range (unitCubeGridPoint 1 2) := by
    ext p
    simp only [mem_image, Finset.mem_coe, Finset.mem_range, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk2 : k < 2 := hk
      interval_cases k <;> exact ⟨_, rfl⟩
    · rintro ⟨a, rfl⟩
      have ha0 : (a 0 : ℕ) < 2 := (a 0).isLt
      rcases (by omega : (a 0 : ℕ) = 0 ∨ (a 0 : ℕ) = 1) with h0 | h1
      · exact ⟨0, by decide, by
          rw [show a = fun _ : Fin 1 ↦ (0 : Fin 2) from
            funext fun j ↦ Fin.ext (by fin_cases j; exact h0)]; rfl⟩
      · exact ⟨1, by decide, by
          rw [show a = fun _ : Fin 1 ↦ (1 : Fin 2) from
            funext fun j ↦ Fin.ext (by fin_cases j; exact h1)]; rfl⟩
  have hb1 := unitCube_grid_residualSupNorm_le (le_refl 1) (by decide) hK hLip z hinj hrange
  have hb2 := unitCube_grid_residualSupNorm_quadratic_le (le_refl 1) (by decide) zero_lt_one
    hKmin hK hSmooth z hinj hrange
  exact ⟨L, L₀, 1, z, zero_lt_one, hKmin, hK, hLip, hSmooth, hinj, hrange,
    by simpa using hb1, by simpa using hb2⟩

end

end Papers.arxiv_2509_13582
