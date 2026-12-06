module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.Defs
public import Mathlib.MeasureTheory.Function.AEMeasurableSequence

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Slow-Fast Filippov Trajectories, Implicit Manifold Derivatives & C^2 Taylor Bounds

Formalizes the analytic setup of Section 2 and Section 3
of `arXiv:2508.03942` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Implicit slow manifold & reduced switching differential**: under `g(x, y_c(x), 0) = 0` near
   `x₀` with differentiable `y_c`, proves `D y_c(x₀) = -[g_y^0]^{-1} g_x^0` and
   `D (x ↦ h(x, y_c(x), 0))(x₀) = h_{rd,x}^0` (Eq. (23), `main.tex:270, 405`).
2. **Uniform `C^2` Taylor and Lipschitz bounds (`Eqs. (15)–(19)`)**: extracts a closed ball
   `closedBall (x₀, y_c(x₀), 0) r₀ ⊆ U` on which `g` and `h` satisfy quadratic Taylor remainder
   bounds `‖φ(p₀ + q) - φ(p₀) - Dφ(p₀) q‖ ≤ M ‖q‖^2`, and `f_±` satisfy uniform Lipschitz bounds
   `‖f_±(p₀ + q) - f_±(p₀)‖ ≤ L_f ‖q‖`.
3. **Full-system non-sliding Filippov trajectory (`NonSlidingFullTraj`)**: models trajectories
   `(x(s), y(s))` of the full slow-fast system Eq. (4) on `[0, T]` with measurable branch
   selector `branch : ℝ → Bool` matching `h > 0` / `h < 0` and avoiding repelling sliding.

## Main declarations

* `Papers.arxiv_2508_03942.SlowFastFilippovSystem.fderiv_yc_eq`: implicit manifold derivative
  `fderiv ℝ S.yc S.x₀ = -S.toLinearized.gyInv.comp S.toLinearized.gx₀`.
* `Papers.arxiv_2508_03942.SlowFastFilippovSystem.fderiv_h_reduced_eq`: reduced switching
  differential `fderiv ℝ (fun x ↦ S.h x (S.yc x) 0) S.x₀ = S.toLinearized.hrdx₀`.
* `Papers.arxiv_2508_03942.SlowFastFilippovSystem.exists_taylor_lipschitz_bounds`: uniform ball
  membership, quadratic Taylor bounds for `g` and `h`, and Lipschitz bounds for `f_±`.
* `Papers.arxiv_2508_03942.NonSlidingFullTraj`: non-sliding trajectory of the full system
  Eq. (4) in slow time `s ∈ [0, T]`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 2
  (`main.tex:196–291`, Eqs. (4), (5), and (8)) and Section 3 (`main.tex:351–452`, Eqs. (21)–(26)).
-/

public section

open Filter Set Topology Metric

namespace Papers.arxiv_2508_03942

/-! ### 1. Full-system non-sliding Filippov trajectory (Eq. (4)) -/

/-- A non-sliding Filippov trajectory `(x(s), y(s))` of the full slow-fast ODE Eq. (4)
in slow time `s ∈ [0, T]` for `ε > 0`, with measurable branch selector `branch : ℝ → Bool`
(`true` when `h > 0`, `false` when `h < 0`), integral slow equation
`x(t) = x(0) + ∫ s in 0..t, f_{branch(s)}(x(s), y(s), ε)`, and fast ODE
`ε \dot y = g(x, y, ε)` (`main.tex:199–207, 302–315`). -/
structure NonSlidingFullTraj {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (S : SlowFastFilippovSystem E F) (ε T : ℝ)
    (x : ℝ → E) (y : ℝ → F) where
  /-- Measurable branch indicator (`true` for `f_+`, `false` for `f_-`). -/
  branch : ℝ → Bool
  /-- Non-negativity of the slow-time horizon `T ≥ 0`. -/
  T_nonneg : 0 ≤ T
  /-- Positivity of singular perturbation parameter `ε > 0`. -/
  eps_pos : 0 < ε
  /-- Continuity of slow state `x` on `[0, T]`. -/
  x_cont : ContinuousOn x (Icc 0 T)
  /-- Continuity of fast state `y` on `[0, T]`. -/
  y_cont : ContinuousOn y (Icc 0 T)
  /-- Measurability of the switching branch selector. -/
  branch_meas : Measurable branch
  /-- Trajectory remains inside the `C^2` domain `U` on `[0, T]`. -/
  in_U : ∀ s ∈ Icc 0 T, (x s, y s, ε) ∈ S.U
  /-- Branch matches `f_+` wherever `h(x, y, ε) > 0`. -/
  branch_pos : ∀ s ∈ Icc 0 T, 0 < S.h (x s) (y s) ε → branch s = true
  /-- Branch matches `f_-` wherever `h(x, y, ε) < 0`. -/
  branch_neg : ∀ s ∈ Icc 0 T, S.h (x s) (y s) ε < 0 → branch s = false
  /-- Integral Filippov slow ODE solution on `[0, T]`. -/
  x_eq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t,
    if branch s then S.fPlus (x s) (y s) ε else S.fMinus (x s) (y s) ε
  /-- Fast ODE `y'(s) = ε⁻¹ g(x(s), y(s), ε)` on `[0, T]`. -/
  y_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (ε⁻¹ • S.g (x t) (y t) ε) (Icc 0 T) t

namespace SlowFastFilippovSystem

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### 2. Partial Fréchet Derivatives and Reduced Switching Manifold Differential -/

private lemma hasFDerivAt_prodTriple_base (S : SlowFastFilippovSystem E F)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E × F × ℝ → G} (hφ : ContDiffOn ℝ 2 φ S.U) :
    HasFDerivAt φ (fderiv ℝ φ (S.x₀, S.yc S.x₀, 0)) (S.x₀, S.yc S.x₀, 0) :=
  ((hφ.differentiableOn (by decide)).differentiableAt
    (S.isOpen_U.mem_nhds S.mem_U)).hasFDerivAt

private lemma fderiv_comp_inl_eq (S : SlowFastFilippovSystem E F)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → F → ℝ → G} (hψ : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ ψ p.1 p.2.1 p.2.2) S.U) :
    fderiv ℝ (fun x ↦ ψ x (S.yc S.x₀) 0) S.x₀ =
      (fderiv ℝ (fun p : E × F × ℝ ↦ ψ p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0)).comp
        (ContinuousLinearMap.inl ℝ E (F × ℝ)) := by
  have hbase := S.hasFDerivAt_prodTriple_base hψ
  have hinl : HasFDerivAt (fun x : E ↦ (x, (S.yc S.x₀, (0 : ℝ))))
      (ContinuousLinearMap.inl ℝ E (F × ℝ)) S.x₀ :=
    hasFDerivAt_prodMk_left S.x₀ (S.yc S.x₀, (0 : ℝ))
  exact (hbase.comp S.x₀ hinl).fderiv

private lemma fderiv_comp_inr_inl_eq (S : SlowFastFilippovSystem E F)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → F → ℝ → G} (hψ : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ ψ p.1 p.2.1 p.2.2) S.U) :
    fderiv ℝ (fun y ↦ ψ S.x₀ y 0) (S.yc S.x₀) =
      (fderiv ℝ (fun p : E × F × ℝ ↦ ψ p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0)).comp
        ((ContinuousLinearMap.inr ℝ E (F × ℝ)).comp (ContinuousLinearMap.inl ℝ F ℝ)) := by
  have hbase := S.hasFDerivAt_prodTriple_base hψ
  have hinr : HasFDerivAt (fun y : F ↦ (S.x₀, (y, (0 : ℝ))))
      ((ContinuousLinearMap.inr ℝ E (F × ℝ)).comp (ContinuousLinearMap.inl ℝ F ℝ)) (S.yc S.x₀) :=
    (hasFDerivAt_prodMk_right S.x₀ (S.yc S.x₀, (0 : ℝ))).comp (S.yc S.x₀)
      (hasFDerivAt_prodMk_left (S.yc S.x₀) (0 : ℝ))
  exact (hbase.comp (S.yc S.x₀) hinr).fderiv

private lemma hasDerivAt_comp_eps (S : SlowFastFilippovSystem E F)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ψ : E → F → ℝ → G} (hψ : ContDiffOn ℝ 2 (fun p : E × F × ℝ ↦ ψ p.1 p.2.1 p.2.2) S.U) :
    HasDerivAt (fun ε : ℝ ↦ ψ S.x₀ (S.yc S.x₀) ε)
      (fderiv ℝ (fun p : E × F × ℝ ↦ ψ p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0) (0, 0, 1)) 0 := by
  have hbase := S.hasFDerivAt_prodTriple_base hψ
  have hcurve : HasDerivAt (fun ε : ℝ ↦ (S.x₀, S.yc S.x₀, ε)) ((0 : E), (0 : F), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) S.x₀).prodMk
      ((hasDerivAt_const (0 : ℝ) (S.yc S.x₀)).prodMk (hasDerivAt_id (0 : ℝ)))
  exact hbase.comp_hasDerivAt 0 hcurve

/-- Total differential of `g` at `(x₀, y_c(x₀), 0)` splits into `g_x^0`, `g_y^0`, and `g_ε^0`. -/
theorem fderiv_g_apply_triple (S : SlowFastFilippovSystem E F) (dx : E) (dy : F) (dε : ℝ) :
    fderiv ℝ (fun p : E × F × ℝ ↦ S.g p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0) (dx, dy, dε) =
      S.toLinearized.gx₀ dx + S.toLinearized.gy₀ dy + dε • S.gε₀ := by
  set Dg := fderiv ℝ (fun p : E × F × ℝ ↦ S.g p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0)
  have hsplit : (dx, dy, dε) = (dx, (0 : F), (0 : ℝ)) +
      ((0 : E), dy, (0 : ℝ)) + dε • ((0 : E), (0 : F), (1 : ℝ)) := by
    ext <;> simp
  have hx : Dg (dx, 0, 0) = S.toLinearized.gx₀ dx := by
    rw [toLinearized_gx₀, S.fderiv_comp_inl_eq S.contDiffOn_g]; rfl
  have hy : Dg (0, dy, 0) = S.toLinearized.gy₀ dy := by
    rw [toLinearized_gy₀, S.fderiv_comp_inr_inl_eq S.contDiffOn_g]; rfl
  have hε : Dg (0, 0, 1) = S.gε₀ := by
    rw [gε₀_def, (S.hasDerivAt_comp_eps S.contDiffOn_g).deriv]
  calc
    Dg (dx, dy, dε)
        = Dg ((dx, 0, 0) + (0, dy, 0) + dε • (0, 0, 1)) := by rw [hsplit]
    _ = Dg (dx, 0, 0) + Dg (0, dy, 0) + dε • Dg (0, 0, 1) := by
          rw [map_add, map_add, map_smul]
    _ = S.toLinearized.gx₀ dx + S.toLinearized.gy₀ dy + dε • S.gε₀ := by rw [hx, hy, hε]

/-- Total differential of `h` at `(x₀, y_c(x₀), 0)` splits into `h_x^0`, `h_y^0`, and `h_ε^0`. -/
theorem fderiv_h_apply_triple (S : SlowFastFilippovSystem E F) (dx : E) (dy : F) (dε : ℝ) :
    fderiv ℝ (fun p : E × F × ℝ ↦ S.h p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0) (dx, dy, dε) =
      S.toLinearized.hx₀ dx + S.toLinearized.hy₀ dy + dε * S.hε₀ := by
  set Dh := fderiv ℝ (fun p : E × F × ℝ ↦ S.h p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0)
  have hsplit : (dx, dy, dε) = (dx, (0 : F), (0 : ℝ)) +
      ((0 : E), dy, (0 : ℝ)) + dε • ((0 : E), (0 : F), (1 : ℝ)) := by
    ext <;> simp
  have hx : Dh (dx, 0, 0) = S.toLinearized.hx₀ dx := by
    rw [toLinearized_hx₀, S.fderiv_comp_inl_eq S.contDiffOn_h]; rfl
  have hy : Dh (0, dy, 0) = S.toLinearized.hy₀ dy := by
    rw [toLinearized_hy₀, S.fderiv_comp_inr_inl_eq S.contDiffOn_h]; rfl
  have hε : Dh (0, 0, 1) = S.hε₀ := by
    rw [hε₀_def, (S.hasDerivAt_comp_eps S.contDiffOn_h).deriv]
  calc
    Dh (dx, dy, dε)
        = Dh ((dx, 0, 0) + (0, dy, 0) + dε • (0, 0, 1)) := by rw [hsplit]
    _ = Dh (dx, 0, 0) + Dh (0, dy, 0) + dε • Dh (0, 0, 1) := by
          rw [map_add, map_add, map_smul]
    _ = S.toLinearized.hx₀ dx + S.toLinearized.hy₀ dy + dε * S.hε₀ := by
          rw [hx, hy, hε, smul_eq_mul]

/-- Implicit manifold derivative `D y_c(x₀) = -[g_y^0]^{-1} g_x^0` whenever `g(x, y_c(x), 0) = 0`
in a neighborhood of `x₀` and `y_c` is differentiable at `x₀` (`main.tex:239–271`). -/
theorem fderiv_yc_eq (S : SlowFastFilippovSystem E F)
    (heq : ∀ᶠ x in 𝓝 S.x₀, S.g x (S.yc x) 0 = 0)
    (hyc : DifferentiableAt ℝ S.yc S.x₀) :
    fderiv ℝ S.yc S.x₀ = -S.toLinearized.gyInv.comp S.toLinearized.gx₀ := by
  set Dg := fderiv ℝ (fun p : E × F × ℝ ↦ S.g p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0)
  have hcomp : HasFDerivAt (fun x : E ↦ S.g x (S.yc x) 0)
      (Dg.comp ((ContinuousLinearMap.id ℝ E).prod
        ((fderiv ℝ S.yc S.x₀).prod (0 : E →L[ℝ] ℝ)))) S.x₀ := by
    have hbase := S.hasFDerivAt_prodTriple_base S.contDiffOn_g
    have hpath : HasFDerivAt (fun x : E ↦ (x, S.yc x, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ S.yc S.x₀).prod (0 : E →L[ℝ] ℝ))) S.x₀ :=
      (hasFDerivAt_id S.x₀).prodMk (hyc.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) S.x₀))
    exact hbase.comp S.x₀ hpath
  have hzero : HasFDerivAt (fun x : E ↦ S.g x (S.yc x) 0) (0 : E →L[ℝ] F) S.x₀ :=
    (hasFDerivAt_const (0 : F) S.x₀).congr_of_eventuallyEq heq
  have hD_zero := hcomp.unique hzero
  ext dx
  have happ := congrArg (fun T : E →L[ℝ] F ↦ T dx) hD_zero
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply] at happ
  change Dg (dx, fderiv ℝ S.yc S.x₀ dx, 0) = 0 at happ
  rw [S.fderiv_g_apply_triple] at happ
  simp only [zero_smul, add_zero] at happ
  have hsolve : S.toLinearized.gy₀ (fderiv ℝ S.yc S.x₀ dx) = -(S.toLinearized.gx₀ dx) :=
    eq_neg_of_add_eq_zero_right happ
  have hinv := congrArg S.toLinearized.gyInv hsolve
  rw [LinearizedSlowFast.gyInv_gy₀, map_neg] at hinv
  simpa using hinv

/-- Reduced switching differential `D (x ↦ h(x, y_c(x), 0))(x₀) = h_{rd,x}^0`
(`main.tex:270, 405`). -/
theorem fderiv_h_reduced_eq (S : SlowFastFilippovSystem E F)
    (heq : ∀ᶠ x in 𝓝 S.x₀, S.g x (S.yc x) 0 = 0)
    (hyc : DifferentiableAt ℝ S.yc S.x₀) :
    fderiv ℝ (fun x ↦ S.h x (S.yc x) 0) S.x₀ = S.toLinearized.hrdx₀ := by
  set Dh := fderiv ℝ (fun p : E × F × ℝ ↦ S.h p.1 p.2.1 p.2.2) (S.x₀, S.yc S.x₀, 0)
  have hcomp : HasFDerivAt (fun x : E ↦ S.h x (S.yc x) 0)
      (Dh.comp ((ContinuousLinearMap.id ℝ E).prod
        ((fderiv ℝ S.yc S.x₀).prod (0 : E →L[ℝ] ℝ)))) S.x₀ := by
    have hbase := S.hasFDerivAt_prodTriple_base S.contDiffOn_h
    have hpath : HasFDerivAt (fun x : E ↦ (x, S.yc x, (0 : ℝ)))
        ((ContinuousLinearMap.id ℝ E).prod ((fderiv ℝ S.yc S.x₀).prod (0 : E →L[ℝ] ℝ))) S.x₀ :=
      (hasFDerivAt_id S.x₀).prodMk (hyc.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) S.x₀))
    exact hbase.comp S.x₀ hpath
  rw [hcomp.fderiv]
  ext dx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]
  change Dh (dx, fderiv ℝ S.yc S.x₀ dx, 0) = S.toLinearized.hrdx₀ dx
  rw [S.fderiv_h_apply_triple, S.fderiv_yc_eq heq hyc]
  simp [LinearizedSlowFast.hrdx₀_apply, sub_eq_add_neg]

/-! ### 3. Local `C^2` Taylor Quadratic & Lipschitz Bounds (`Eqs. (15)–(19)`) -/

private lemma exists_quadratic_taylor_bound_of_contDiffOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {U : Set X} {p₀ : X} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) {r : ℝ} (hball : closedBall p₀ r ⊆ U) :
    ∃ M ≥ 0, ∀ q : X, ‖q‖ ≤ r →
      ‖φ (p₀ + q) - φ p₀ - fderiv ℝ φ p₀ q‖ ≤ M * ‖q‖ ^ 2 := by
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by norm_num)
  have hf''_cont : ContinuousOn (fderiv ℝ (fderiv ℝ φ)) U :=
    hf'.continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨M, hM⟩ := (isCompact_closedBall p₀ r).exists_bound_of_continuousOn
    (hf''_cont.mono hball)
  have hM_nn : 0 ≤ max M 0 := le_max_right M 0
  have hf'_diff : ∀ z ∈ closedBall p₀ r, DifferentiableAt ℝ (fderiv ℝ φ) z := fun z hz ↦
    (hf'.differentiableOn (by decide)).differentiableAt (hU.mem_nhds (hball hz))
  have hφ_diff : ∀ z ∈ closedBall p₀ r, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.differentiableOn (by decide)).differentiableAt (hU.mem_nhds (hball hz))
  refine ⟨max M 0, hM_nn, fun q hq ↦ ?_⟩
  have hball_q : closedBall p₀ ‖q‖ ⊆ closedBall p₀ r := closedBall_subset_closedBall hq
  have hp₀_mem : p₀ ∈ closedBall p₀ ‖q‖ := mem_closedBall_self (norm_nonneg q)
  have hpq_mem : p₀ + q ∈ closedBall p₀ ‖q‖ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hmvt_deriv : ∀ z ∈ closedBall p₀ ‖q‖, ‖fderiv ℝ φ z - fderiv ℝ φ p₀‖ ≤ max M 0 * ‖q‖ := by
    intro z hz
    have hm := (convex_closedBall p₀ ‖q‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ hf'_diff w (hball_q hw))
      (fun w hw ↦ (hM w (hball_q hw)).trans (le_max_left M 0))
      hp₀_mem hz
    have hz_norm : ‖z - p₀‖ ≤ ‖q‖ := by rwa [mem_closedBall, dist_eq_norm] at hz
    exact hm.trans (mul_le_mul_of_nonneg_left hz_norm hM_nn)
  have hmvt_val := (convex_closedBall p₀ ‖q‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz ↦ hφ_diff z (hball_q hz)) hmvt_deriv hp₀_mem hpq_mem
  have hsub_eq : p₀ + q - p₀ = q := add_sub_cancel_left p₀ q
  rw [hsub_eq] at hmvt_val
  exact hmvt_val.trans_eq (by ring)

private lemma exists_lipschitz_bound_of_contDiffOn {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {φ : X → Y} {U : Set X} {p₀ : X} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ 2 φ U) {r : ℝ} (hball : closedBall p₀ r ⊆ U) :
    ∃ L ≥ 0, ∀ q : X, ‖q‖ ≤ r → ‖φ (p₀ + q) - φ p₀‖ ≤ L * ‖q‖ := by
  have hf'_cont : ContinuousOn (fderiv ℝ φ) U := hφ.continuousOn_fderiv_of_isOpen hU (by norm_num)
  obtain ⟨L, hL⟩ := (isCompact_closedBall p₀ r).exists_bound_of_continuousOn
    (hf'_cont.mono hball)
  have hφ_diff : ∀ z ∈ closedBall p₀ r, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.differentiableOn (by decide)).differentiableAt (hU.mem_nhds (hball hz))
  refine ⟨max L 0, le_max_right L 0, fun q hq ↦ ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg q).trans hq
  have hp₀_mem : p₀ ∈ closedBall p₀ r := mem_closedBall_self hr0
  have hpq_mem : p₀ + q ∈ closedBall p₀ r := by
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have hm := (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le
    hφ_diff (fun z hz ↦ (hL z hz).trans (le_max_left L 0)) hp₀_mem hpq_mem
  rwa [add_sub_cancel_left] at hm

/-- Existence of a radius `r₀ > 0` with `closedBall (x₀, y_c(x₀), 0) r₀ ⊆ U`, uniform `C^2`
quadratic Taylor remainder bounds for `g` and `h`, and uniform Lipschitz bounds for `f_+` and
`f_-` (Eqs. (19), (21), `main.tex:389–403`). -/
theorem exists_taylor_lipschitz_bounds (S : SlowFastFilippovSystem E F) :
    ∃ r₀ M L_f : ℝ, 0 < r₀ ∧ 0 ≤ M ∧ 0 ≤ L_f ∧
      closedBall (S.x₀, S.yc S.x₀, (0 : ℝ)) r₀ ⊆ S.U ∧
      (∀ (dx : E) (dy : F) (ε : ℝ),
        ‖(dx, dy, ε)‖ ≤ r₀ →
        ‖S.g (S.x₀ + dx) (S.yc S.x₀ + dy) ε -
            (S.toLinearized.gx₀ dx + S.toLinearized.gy₀ dy + ε • S.gε₀)‖ ≤
          M * ‖(dx, dy, ε)‖ ^ 2) ∧
      (∀ (dx : E) (dy : F) (ε : ℝ),
        ‖(dx, dy, ε)‖ ≤ r₀ →
        |S.h (S.x₀ + dx) (S.yc S.x₀ + dy) ε -
            (S.toLinearized.hx₀ dx + S.toLinearized.hy₀ dy + ε * S.hε₀)| ≤
          M * ‖(dx, dy, ε)‖ ^ 2) ∧
      (∀ (dx : E) (dy : F) (ε : ℝ),
        ‖(dx, dy, ε)‖ ≤ r₀ →
        ‖S.fPlus (S.x₀ + dx) (S.yc S.x₀ + dy) ε - S.toLinearized.fPlus₀‖ ≤
          L_f * ‖(dx, dy, ε)‖ ∧
        ‖S.fMinus (S.x₀ + dx) (S.yc S.x₀ + dy) ε - S.toLinearized.fMinus₀‖ ≤
          L_f * ‖(dx, dy, ε)‖) := by
  obtain ⟨r₁, hr₁, hball_open⟩ := Metric.isOpen_iff.1 S.isOpen_U (S.x₀, S.yc S.x₀, 0) S.mem_U
  set r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hball : closedBall (S.x₀, S.yc S.x₀, (0 : ℝ)) r₀ ⊆ S.U :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hball_open
  obtain ⟨Mg, hMg, htg⟩ := exists_quadratic_taylor_bound_of_contDiffOn S.isOpen_U
    S.contDiffOn_g hball
  obtain ⟨Mh, hMh, hth⟩ := exists_quadratic_taylor_bound_of_contDiffOn S.isOpen_U
    S.contDiffOn_h hball
  obtain ⟨Lp, hLp, hlp⟩ := exists_lipschitz_bound_of_contDiffOn S.isOpen_U
    S.contDiffOn_fPlus hball
  obtain ⟨Lm, hLm, hlm⟩ := exists_lipschitz_bound_of_contDiffOn S.isOpen_U
    S.contDiffOn_fMinus hball
  refine ⟨r₀, max Mg Mh, max Lp Lm, hr₀, le_max_of_le_left hMg, le_max_of_le_left hLp, hball,
    ?_, ?_, ?_⟩
  · intro dx dy ε hq
    have h1 := htg (dx, dy, ε) hq
    have hp : (S.x₀, S.yc S.x₀, (0 : ℝ)) + (dx, dy, ε) =
        (S.x₀ + dx, S.yc S.x₀ + dy, ε) := by ext <;> simp
    rw [hp, S.g_yc_zero, sub_zero, S.fderiv_g_apply_triple] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left Mg Mh) (sq_nonneg _))
  · intro dx dy ε hq
    have h1 := hth (dx, dy, ε) hq
    have hp : (S.x₀, S.yc S.x₀, (0 : ℝ)) + (dx, dy, ε) =
        (S.x₀ + dx, S.yc S.x₀ + dy, ε) := by ext <;> simp
    rw [hp, S.h_yc_zero, sub_zero, S.fderiv_h_apply_triple] at h1
    simpa only [Real.norm_eq_abs] using
      h1.trans (mul_le_mul_of_nonneg_right (le_max_right Mg Mh) (sq_nonneg _))
  · intro dx dy ε hq
    have hp : (S.x₀, S.yc S.x₀, (0 : ℝ)) + (dx, dy, ε) =
        (S.x₀ + dx, S.yc S.x₀ + dy, ε) := by ext <;> simp
    have h1 := hlp (dx, dy, ε) hq
    have h2 := hlm (dx, dy, ε) hq
    rw [hp, ← toLinearized_fPlus₀] at h1
    rw [hp, ← toLinearized_fMinus₀] at h2
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left Lp Lm) (norm_nonneg _)),
      h2.trans (mul_le_mul_of_nonneg_right (le_max_right Lp Lm) (norm_nonneg _))⟩

end General

end SlowFastFilippovSystem

end Papers.arxiv_2508_03942
