module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guowei Dai, Yingxin Sun, "Complete spectrum
   of the Robin eigenvalue problem on the ball", arXiv:2510.26331,
   https://arxiv.org/abs/2510.26331. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2510_26331.Defs
public import Papers.arxiv_2510_26331.OneDimRobin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2: Complete Spectrum of the One-Dimensional Robin Problem (Proposition 2.1)

This module completes the formalization of Section 2 of Guowei Dai and Yingxin Sun,
*"Complete spectrum of the Robin eigenvalue problem on the ball"* (`arXiv:2510.26331v3`),
under standard Lean axioms:

1. **Elementary ODE uniqueness and eigenpair classification** on $[0, 1]$ for $\mu > 0$,
   $\mu = 0$, and $\mu < 0$.
2. **Ordered enumeration** `oneDimRobinEigenvalue α m` ($m \ge 1$) and explicit eigenfunction
   generators `oneDimRobinMode α m`, with strict monotonicity, divergence to $+\infty$,
   completeness, and uniqueness of the enumeration.
3. **Proposition 2.1(a), (b), and (c)**: sign structure, interval bounds, characteristic
   equations, and one-dimensional eigenspace characterization across all five regimes of $\alpha$.
4. **Post-proof results and errata**: exact negative eigenvalue count threshold at $\alpha = -2$,
   divergence of $\mu_1(\alpha), \mu_2(\alpha) \to -\infty$ as $\alpha \to -\infty$, disproof of
   the positivity wording for $\alpha \le 0$, and disproof plus sharp repair of the $\alpha > 0$
   interval remarks for $\mu_1$ and $\mu_2$.
-/

public section

namespace Papers.arxiv_2510_26331

open Set Filter Real
open scoped Real Topology

/-! ## Section 1: Elementary ODE Uniqueness and Eigenpair Classification -/

private lemma hasDerivAt_and_continuousOn_of_ode {u : ℝ → ℝ} {μ : ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -iteratedDeriv 2 u x = μ * u x) :
    ContinuousOn u (Icc 0 1) ∧
      ContinuousOn (derivWithin u (Icc 0 1)) (Icc 0 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (derivWithin u (Icc 0 1) x) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (derivWithin u (Icc 0 1)) (-μ * u x) x) := by
  have hv_cd : ContDiffOn ℝ 1 (derivWithin u (Icc 0 1)) (Icc 0 1) :=
    hu.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  refine ⟨hu.continuousOn, hv_cd.continuousOn, ?_, ?_⟩
  · intro x hx
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    rw [derivWithin_of_mem_nhds hmem]
    exact ((hu.contDiffAt hmem).differentiableAt (by norm_num)).hasDerivAt
  · intro x hx
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdiff : DifferentiableAt ℝ (derivWithin u (Icc 0 1)) x :=
      (hv_cd.differentiableOn one_ne_zero).differentiableAt hmem
    have hev : derivWithin u (Icc 0 1) =ᶠ[𝓝 x] deriv u :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    have h2 : deriv (derivWithin u (Icc 0 1)) x = -μ * u x := by
      rw [hev.deriv_eq]
      have h := hode x hx
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    rw [← h2]
    exact hdiff.hasDerivAt

private lemma eq_at_zero_of_hasDerivAt_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 x) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = f 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · rfl
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hx_pos
      (hcont.mono (Icc_subset_Icc_right hx.2))
      (fun y hy ↦ hderiv y ⟨hy.1, lt_of_lt_of_le hy.2 hx.2⟩)
    have h0 : (f x - f 0) / (x - 0) = 0 := hc.symm
    rw [sub_zero, div_eq_zero_iff] at h0
    exact sub_eq_zero.mp (h0.resolve_right (ne_of_gt hx_pos))

private lemma hasDerivAt_cos_mul (k x : ℝ) :
    HasDerivAt (fun t ↦ cos (k * t)) (-k * sin (k * x)) x :=
  ((hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id x).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (k x : ℝ) :
    HasDerivAt (fun t ↦ sin (k * t)) (k * cos (k * x)) x :=
  ((hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id x).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_exp_mul (a x : ℝ) :
    HasDerivAt (fun t ↦ exp (a * t)) (a * exp (a * x)) x :=
  ((hasDerivAt_exp (a * x)).comp x ((hasDerivAt_id x).const_mul a)).congr_deriv (by ring)

private lemma exists_ne_zero_on_Ioo_of_continuous_of_ne_zero_at_zero {g : ℝ → ℝ}
    (hg : Continuous g) (h0 : g 0 ≠ 0) :
    ∃ x ∈ Ioo (0 : ℝ) 1, g x ≠ 0 := by
  have hev1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioo (0 : ℝ) 1 :=
    eventually_nhdsWithin_iff.mpr
      ((eventually_lt_nhds zero_lt_one).mono fun _ h1 h2 ↦ ⟨h2, h1⟩)
  have hev2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), g x ≠ 0 :=
    (hg.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  exact (hev1.and hev2).exists

private lemma isOneDimRobinEigenpair_of_hasDerivAt {α μ : ℝ} {g g' : ℝ → ℝ}
    (hcd : ContDiff ℝ 2 g) (h0 : g 0 ≠ 0)
    (hd1 : ∀ x, HasDerivAt g (g' x) x) (hd2 : ∀ x, HasDerivAt g' (-μ * g x) x)
    (hbc0 : -g' 0 + α * g 0 = 0) (hbc1 : g' 1 + α * g 1 = 0) :
    IsOneDimRobinEigenpair α μ g := by
  rw [isOneDimRobinEigenpair_iff]
  refine ⟨hcd.contDiffOn,
    exists_ne_zero_on_Ioo_of_continuous_of_ne_zero_at_zero hcd.continuous h0, ?_, ?_, ?_⟩
  · intro x _
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv g = g' from funext fun t ↦ (hd1 t).deriv, (hd2 x).deriv]
    ring
  · rwa [(hd1 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
  · rwa [(hd1 1).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩)]

private lemma isOneDimRobinEigenpair_congr {α μ : ℝ} {u g : ℝ → ℝ}
    (hg : IsOneDimRobinEigenpair α μ g) (heq : EqOn u g (Icc 0 1)) :
    IsOneDimRobinEigenpair α μ u := by
  rw [isOneDimRobinEigenpair_iff] at hg ⊢
  rcases hg with ⟨hcd, ⟨x₀, hx₀, hgx₀⟩, hode, hbc0, hbc1⟩
  have heq_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, u =ᶠ[𝓝 x] g := fun x hx ↦
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ heq (Ioo_subset_Icc_self hy)
  refine ⟨hcd.congr heq, ⟨x₀, hx₀, by rwa [heq (Ioo_subset_Icc_self hx₀)]⟩, ?_, ?_, ?_⟩
  · intro x hx
    rw [(heq_Ioo x hx).iteratedDeriv_eq 2, heq (Ioo_subset_Icc_self hx)]
    exact hode x hx
  · rw [derivWithin_congr heq (heq ⟨le_rfl, zero_le_one⟩), heq ⟨le_rfl, zero_le_one⟩]
    exact hbc0
  · rw [derivWithin_congr heq (heq ⟨zero_le_one, le_rfl⟩), heq ⟨zero_le_one, le_rfl⟩]
    exact hbc1

private lemma isOneDimRobinEigenpair_smul {α μ c : ℝ} {g : ℝ → ℝ}
    (hc : c ≠ 0) (hg : IsOneDimRobinEigenpair α μ g) :
    IsOneDimRobinEigenpair α μ (fun x ↦ c * g x) := by
  rw [isOneDimRobinEigenpair_iff] at hg ⊢
  rcases hg with ⟨hcd, ⟨x₀, hx₀, hgx₀⟩, hode, hbc0, hbc1⟩
  have hv_cd : ContDiffOn ℝ 1 (derivWithin g (Icc 0 1)) (Icc 0 1) :=
    hcd.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  refine ⟨contDiffOn_const.mul hcd, ⟨x₀, hx₀, mul_ne_zero hc hgx₀⟩, ?_, ?_, ?_⟩
  · intro x hx
    have hmem : Icc (0 : ℝ) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hd1 : deriv (fun t ↦ c * g t) =ᶠ[𝓝 x] fun t ↦ c * deriv g t :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
        deriv_const_mul c ((hcd.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt (by norm_num))
    have hev : deriv g =ᶠ[𝓝 x] derivWithin g (Icc 0 1) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun t ht ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    have hdiff : DifferentiableAt ℝ (deriv g) x :=
      ((hv_cd.differentiableOn one_ne_zero).differentiableAt hmem).congr_of_eventuallyEq hev
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq, deriv_const_mul c hdiff]
    have h := hode x hx
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    linarith [congrArg (c * ·) h]
  · rw [derivWithin_const_mul c ((hcd.differentiableOn (by norm_num)) 0 ⟨le_rfl, zero_le_one⟩)]
    linarith [congrArg (c * ·) hbc0]
  · rw [derivWithin_const_mul c ((hcd.differentiableOn (by norm_num)) 1 ⟨zero_le_one, le_rfl⟩)]
    linarith [congrArg (c * ·) hbc1]

/-- Uniqueness for $-u'' = \mu u$ on $[0, 1]$ when $\mu > 0$: both $u$ and its boundary
derivative agree on $[0, 1]$ with the oscillatory initial-value solution determined at $0$. -/
theorem oneDimOde_eq_of_pos {u : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hu : ContDiffOn ℝ 2 u (Icc 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -iteratedDeriv 2 u x = μ * u x) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x = u 0 * cos (√μ * x) + (derivWithin u (Icc 0 1) 0 / √μ) * sin (√μ * x) ∧
      derivWithin u (Icc 0 1) x =
        -√μ * u 0 * sin (√μ * x) + derivWithin u (Icc 0 1) 0 * cos (√μ * x) := by
  set k := √μ
  have hk_ne : k ≠ 0 := ne_of_gt (sqrt_pos.mpr hμ)
  have hk2 : k ^ 2 = μ := sq_sqrt (le_of_lt hμ)
  set v := derivWithin u (Icc 0 1)
  set A := u 0
  set B := v 0 / k
  rcases hasDerivAt_and_continuousOn_of_ode hu hode with ⟨hu_c, hv_c, hu_d, hv_d⟩
  let w : ℝ → ℝ := fun x ↦ u x - (A * cos (k * x) + B * sin (k * x))
  let w₁ : ℝ → ℝ := fun x ↦ v x - (-k * A * sin (k * x) + k * B * cos (k * x))
  let E : ℝ → ℝ := fun x ↦ k ^ 2 * w x ^ 2 + w₁ x ^ 2
  have hcos_c : ContinuousOn (fun x ↦ cos (k * x)) (Icc 0 1) :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hsin_c : ContinuousOn (fun x ↦ sin (k * x)) (Icc 0 1) :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hE_c : ContinuousOn E (Icc 0 1) :=
    (continuousOn_const.mul ((hu_c.sub ((continuousOn_const.mul hcos_c).add
      (continuousOn_const.mul hsin_c))).pow 2)).add
      ((hv_c.sub ((continuousOn_const.mul hsin_c).add (continuousOn_const.mul hcos_c))).pow 2)
  have hE_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt E 0 x := by
    intro x hx
    have hw_d : HasDerivAt w (w₁ x) x := by
      refine ((hu_d x hx).sub (((hasDerivAt_cos_mul k x).const_mul A).add
        ((hasDerivAt_sin_mul k x).const_mul B))).congr_deriv ?_
      dsimp only [w₁]; ring
    have hw1_d : HasDerivAt w₁ (-k ^ 2 * w x) x := by
      refine ((hv_d x hx).sub (((hasDerivAt_sin_mul k x).const_mul (-k * A)).add
        ((hasDerivAt_cos_mul k x).const_mul (k * B)))).congr_deriv ?_
      dsimp only [w]; rw [← hk2]; ring
    exact (((hw_d.pow 2).const_mul (k ^ 2)).add (hw1_d.pow 2)).congr_deriv (by ring)
  have hE0 : E 0 = 0 := by
    dsimp only [E, w, w₁, A, B]
    simp [mul_div_cancel₀ _ hk_ne]
  intro x hx
  have hEx : E x = 0 := (eq_at_zero_of_hasDerivAt_zero hE_c hE_d x hx).trans hE0
  have h1 : 0 ≤ k ^ 2 * w x ^ 2 := mul_nonneg (sq_nonneg k) (sq_nonneg (w x))
  have h2 : 0 ≤ w₁ x ^ 2 := sq_nonneg (w₁ x)
  have hw0 : w x = 0 := by
    rcases mul_eq_zero.mp (by linarith : k ^ 2 * w x ^ 2 = 0) with h | h
    · exact absurd (sq_eq_zero_iff.mp h) hk_ne
    · exact sq_eq_zero_iff.mp h
  have hw10 : w₁ x = 0 := sq_eq_zero_iff.mp (by linarith)
  dsimp only [w, w₁, A, B] at hw0 hw10
  rw [mul_div_cancel₀ _ hk_ne] at hw10
  exact ⟨by linarith, by linarith⟩

/-- Uniqueness for $-u'' = 0$ on $[0, 1]$: every $C^2$ solution is affine. -/
theorem oneDimOde_eq_of_zero {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Icc 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -iteratedDeriv 2 u x = 0 * u x) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x = u 0 + derivWithin u (Icc 0 1) 0 * x ∧
      derivWithin u (Icc 0 1) x = derivWithin u (Icc 0 1) 0 := by
  set v := derivWithin u (Icc 0 1)
  rcases hasDerivAt_and_continuousOn_of_ode hu hode with ⟨hu_c, hv_c, hu_d, hv_d⟩
  have hv_const : ∀ x ∈ Icc (0 : ℝ) 1, v x = v 0 :=
    eq_at_zero_of_hasDerivAt_zero hv_c fun x hx ↦ by simpa using hv_d x hx
  let w : ℝ → ℝ := fun x ↦ u x - (u 0 + v 0 * x)
  have hw_c : ContinuousOn w (Icc 0 1) :=
    hu_c.sub (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
  have hw_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w 0 x := by
    intro x hx
    have hd : HasDerivAt (fun t ↦ u 0 + v 0 * t) (v 0) x :=
      ((hasDerivAt_const x (u 0)).add ((hasDerivAt_id x).const_mul (v 0))).congr_deriv (by ring)
    refine ((hu_d x hx).sub hd).congr_deriv ?_
    have hvx : derivWithin u (Icc 0 1) x = v 0 := hv_const x (Ioo_subset_Icc_self hx)
    rw [hvx, sub_self]
  intro x hx
  have hwx : w x = 0 :=
    (eq_at_zero_of_hasDerivAt_zero hw_c hw_d x hx).trans (by dsimp only [w]; ring)
  exact ⟨by dsimp only [w] at hwx; linarith, hv_const x hx⟩

/-- Uniqueness for $-u'' = \mu u$ on $[0, 1]$ when $\mu < 0$: every $C^2$ solution is a linear
combination of $e^{-\sqrt{-\mu}x}$ and $e^{\sqrt{-\mu}x}$. -/
theorem oneDimOde_eq_of_neg {u : ℝ → ℝ} {μ : ℝ} (hμ : μ < 0)
    (hu : ContDiffOn ℝ 2 u (Icc 0 1))
    (hode : ∀ x ∈ Ioo (0 : ℝ) 1, -iteratedDeriv 2 u x = μ * u x) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      u x = ((√(-μ) * u 0 - derivWithin u (Icc 0 1) 0) / (2 * √(-μ))) * exp (-√(-μ) * x) +
        ((√(-μ) * u 0 + derivWithin u (Icc 0 1) 0) / (2 * √(-μ))) * exp (√(-μ) * x) ∧
      derivWithin u (Icc 0 1) x =
        -√(-μ) * ((√(-μ) * u 0 - derivWithin u (Icc 0 1) 0) / (2 * √(-μ))) * exp (-√(-μ) * x) +
        √(-μ) * ((√(-μ) * u 0 + derivWithin u (Icc 0 1) 0) / (2 * √(-μ))) * exp (√(-μ) * x) := by
  set κ := √(-μ)
  have hκ_ne : κ ≠ 0 := ne_of_gt (sqrt_pos.mpr (neg_pos.mpr hμ))
  have hκ2 : κ ^ 2 = -μ := sq_sqrt (le_of_lt (neg_pos.mpr hμ))
  set v := derivWithin u (Icc 0 1)
  rcases hasDerivAt_and_continuousOn_of_ode hu hode with ⟨hu_c, hv_c, hu_d, hv_d⟩
  let fp : ℝ → ℝ := fun x ↦ exp (-κ * x) * (v x + κ * u x)
  let fm : ℝ → ℝ := fun x ↦ exp (κ * x) * (v x - κ * u x)
  have hfp_c : ContinuousOn fp (Icc 0 1) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hv_c.add (continuousOn_const.mul hu_c))
  have hfm_c : ContinuousOn fm (Icc 0 1) :=
    (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hv_c.sub (continuousOn_const.mul hu_c))
  have hfp_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt fp 0 x := fun x hx ↦ by
    refine ((hasDerivAt_exp_mul (-κ) x).mul
      ((hv_d x hx).add ((hu_d x hx).const_mul κ))).congr_deriv ?_
    dsimp only [Pi.add_apply]; rw [show -μ = κ ^ 2 from hκ2.symm]; ring
  have hfm_d : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt fm 0 x := fun x hx ↦ by
    refine ((hasDerivAt_exp_mul κ x).mul
      ((hv_d x hx).sub ((hu_d x hx).const_mul κ))).congr_deriv ?_
    dsimp only [Pi.sub_apply]; rw [show -μ = κ ^ 2 from hκ2.symm]; ring
  intro x hx
  have hfp_eq : exp (-κ * x) * (v x + κ * u x) = v 0 + κ * u 0 := by
    have h := eq_at_zero_of_hasDerivAt_zero hfp_c hfp_d x hx
    dsimp only [fp] at h; simpa using h
  have hfm_eq : exp (κ * x) * (v x - κ * u x) = v 0 - κ * u 0 := by
    have h := eq_at_zero_of_hasDerivAt_zero hfm_c hfm_d x hx
    dsimp only [fm] at h; simpa using h
  have hsum : v x + κ * u x = (v 0 + κ * u 0) * exp (κ * x) := by
    have h := congrArg (· * exp (κ * x)) hfp_eq
    rw [mul_right_comm, ← exp_add, show -κ * x + κ * x = 0 by ring, exp_zero, one_mul] at h
    exact h
  have hdiff : v x - κ * u x = (v 0 - κ * u 0) * exp (-κ * x) := by
    have h := congrArg (· * exp (-κ * x)) hfm_eq
    rw [mul_right_comm, ← exp_add, show κ * x + -κ * x = 0 by ring, exp_zero, one_mul] at h
    exact h
  have h2κ : 2 * κ ≠ 0 := mul_ne_zero two_ne_zero hκ_ne
  constructor
  · have h2u : 2 * κ * u x = (κ * u 0 - v 0) * exp (-κ * x) + (κ * u 0 + v 0) * exp (κ * x) := by
      linarith
    have hdiv := congrArg (· / (2 * κ)) h2u
    rw [mul_div_cancel_left₀ _ h2κ, add_div, mul_div_right_comm, mul_div_right_comm] at hdiv
    exact hdiv
  · have h2v : 2 * κ * v x =
        -κ * (κ * u 0 - v 0) * exp (-κ * x) + κ * (κ * u 0 + v 0) * exp (κ * x) := by
      have h2 : 2 * v x = (v 0 - κ * u 0) * exp (-κ * x) + (v 0 + κ * u 0) * exp (κ * x) := by
        linarith
      linarith [congrArg (κ * ·) h2]
    have hdiv := congrArg (· / (2 * κ)) h2v
    rw [mul_div_cancel_left₀ _ h2κ, add_div] at hdiv
    rw [hdiv]
    ring

private lemma tanh_half_eq_exp_div {κ : ℝ} :
    tanh (κ / 2) = (exp κ - 1) / (exp κ + 1) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have he : exp (κ / 2) ≠ 0 := exp_ne_zero _
  have hsq : exp (κ / 2) * exp (κ / 2) = exp κ := by rw [← exp_add]; congr 1; ring
  have hinv : exp (-(κ / 2)) * exp (κ / 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [← mul_div_mul_right _ _ (mul_ne_zero two_ne_zero he)]
  congr 1 <;> linarith [hsq, hinv]

private lemma coth_half_eq_exp_div {κ : ℝ} :
    cosh (κ / 2) / sinh (κ / 2) = (exp κ + 1) / (exp κ - 1) := by
  rw [← inv_div, ← tanh_eq_sinh_div_cosh, tanh_half_eq_exp_div, inv_div]

/-- For every $\mu < 0$, $\alpha_-(\mu) < -2$. -/
theorem oneDimAlphaMinusNeg_lt_neg_two {μ : ℝ} (hμ : μ < 0) :
    oneDimAlphaMinusNeg μ < -2 := by
  have hhalf : μ / 2 < 0 := by linarith
  have hlt : oneDimAlphaMinusNeg μ < oneDimAlphaMinusNeg (μ / 2) :=
    strictMonoOn_oneDimAlphaMinusNeg hμ hhalf (by linarith)
  have hle : oneDimAlphaMinusNeg (μ / 2) ≤ -2 := by
    refine ge_of_tendsto tendsto_oneDimAlphaMinusNeg_zero ?_
    refine eventually_nhdsWithin_iff.mpr ((eventually_gt_nhds hhalf).mono fun y hy1 hy2 ↦ ?_)
    exact le_of_lt (strictMonoOn_oneDimAlphaMinusNeg hhalf hy2 hy1)
  linarith

/-- For every $k \in (0, \pi)$, $-2 < \alpha_-(k)$. -/
theorem neg_two_lt_oneDimAlphaMinusPos_of_mem_Ioo {k : ℝ} (hk : k ∈ Ioo 0 π) :
    -2 < oneDimAlphaMinusPos k := by
  have hhalf : k / 2 ∈ Ioo (0 : ℝ) π := ⟨half_pos hk.1, by linarith [hk.1, hk.2]⟩
  have hmono : StrictMonoOn oneDimAlphaMinusPos (Ioo 0 π) := by
    simpa using strictMonoOn_oneDimAlphaMinusPos 0
  have hlt : oneDimAlphaMinusPos (k / 2) < oneDimAlphaMinusPos k :=
    hmono hhalf hk (by linarith [hk.1])
  have hle : -2 ≤ oneDimAlphaMinusPos (k / 2) := by
    refine le_of_tendsto tendsto_oneDimAlphaMinusPos_right_zero ?_
    refine eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds hhalf.1).mono fun y hy1 hy2 ↦ ?_)
    exact le_of_lt (hmono ⟨hy2, lt_trans hy1 hhalf.2⟩ hhalf hy1)
  linarith

private lemma isOneDimRobinEigenpair_oneDimPosMode {α μ : ℝ} (hα : α ≠ 0) (hμ : 0 < μ)
    (hrel : (α ^ 2 - μ) * sin √μ + 2 * α * √μ * cos √μ = 0) :
    IsOneDimRobinEigenpair α μ (oneDimPosMode α μ) := by
  have hk_ne : √μ ≠ 0 := ne_of_gt (sqrt_pos.mpr hμ)
  have hk2 : √μ ^ 2 = μ := sq_sqrt (le_of_lt hμ)
  have hfun : oneDimPosMode α μ = fun x ↦ (√μ / α) * cos (√μ * x) + sin (√μ * x) :=
    funext (oneDimPosMode_apply α μ)
  have hcd : ContDiff ℝ 2 (oneDimPosMode α μ) := by rw [hfun]; fun_prop
  refine isOneDimRobinEigenpair_of_hasDerivAt
    (g' := fun x ↦ -(√μ ^ 2 / α) * sin (√μ * x) + √μ * cos (√μ * x)) hcd ?_ ?_ ?_ ?_ ?_
  · rw [oneDimPosMode_apply]; simp [hk_ne, hα]
  · intro x
    refine ((((hasDerivAt_cos_mul √μ x).const_mul (√μ / α)).add
      (hasDerivAt_sin_mul √μ x)).congr_of_eventuallyEq
      (Eventually.of_forall (oneDimPosMode_apply α μ))).congr_deriv (by ring)
  · intro x
    refine (((hasDerivAt_sin_mul √μ x).const_mul (-(√μ ^ 2 / α))).add
      ((hasDerivAt_cos_mul √μ x).const_mul √μ)).congr_deriv ?_
    rw [oneDimPosMode_apply]
    have h1 : -(√μ ^ 2 / α) * (√μ * cos (√μ * x)) + √μ * (-√μ * sin (√μ * x)) =
        -(√μ ^ 2 * (√μ / α * cos (√μ * x) + sin (√μ * x))) := by ring
    rw [h1, hk2]; ring
  · rw [oneDimPosMode_apply]; simp [mul_div_cancel₀ _ hα]
  · rw [oneDimPosMode_apply, mul_one]
    have hbc : -(√μ ^ 2 / α) * sin √μ + √μ * cos √μ + α * (√μ / α * cos √μ + sin √μ) =
        ((α ^ 2 - μ) * sin √μ + 2 * α * √μ * cos √μ) / α := by
      calc
        -(√μ ^ 2 / α) * sin √μ + √μ * cos √μ + α * (√μ / α * cos √μ + sin √μ)
            = ((α ^ 2 - √μ ^ 2) * sin √μ + 2 * α * √μ * cos √μ) / α := by field_simp [hα]; ring
        _ = ((α ^ 2 - μ) * sin √μ + 2 * α * √μ * cos √μ) / α := by rw [hk2]
    rw [hbc, hrel, zero_div]

private lemma isOneDimRobinEigenpair_iff_of_alpha_ne_zero_pos {α μ : ℝ}
    (hα : α ≠ 0) (hμ : 0 < μ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α μ u ↔
      (α = oneDimAlphaPlusPos √μ ∨ α = oneDimAlphaMinusPos √μ) ∧ sin √μ ≠ 0 ∧
        ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimPosMode α μ x := by
  have hk_ne : √μ ≠ 0 := ne_of_gt (sqrt_pos.mpr hμ)
  have hk2 : √μ ^ 2 = μ := sq_sqrt (le_of_lt hμ)
  constructor
  · intro hu
    rw [isOneDimRobinEigenpair_iff] at hu
    rcases hu with ⟨hcd, ⟨x₀, hx₀, hux₀⟩, hode, hbc0, hbc1⟩
    have hsol := oneDimOde_eq_of_pos hμ hcd hode
    have hv0 : derivWithin u (Icc 0 1) 0 = α * u 0 := by linarith
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      have hx := (hsol x₀ (Ioo_subset_Icc_self hx₀)).1
      rw [hv0, h0] at hx
      simp only [zero_mul, mul_zero, zero_div, add_zero] at hx
      exact hux₀ hx
    have hbc_rel : (α ^ 2 - √μ ^ 2) * sin √μ + 2 * α * √μ * cos √μ = 0 := by
      rcases hsol 1 ⟨zero_le_one, le_rfl⟩ with ⟨hu1, hv1⟩
      rw [hu1, hv1, hv0, mul_one] at hbc1
      have hfac :
          -√μ * u 0 * sin √μ + α * u 0 * cos √μ +
              α * (u 0 * cos √μ + α * u 0 / √μ * sin √μ) =
            (u 0 / √μ) * ((α ^ 2 - √μ ^ 2) * sin √μ + 2 * α * √μ * cos √μ) := by
        field_simp [hk_ne]; ring
      rw [hfac, mul_eq_zero] at hbc1
      exact hbc1.resolve_left (div_ne_zero hu0_ne hk_ne)
    set c := derivWithin u (Icc 0 1) 0 / √μ
    have hc_ne : c ≠ 0 := div_ne_zero (by rw [hv0]; exact mul_ne_zero hα hu0_ne) hk_ne
    have hu_eq : ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimPosMode α μ x := by
      intro x hx
      rw [(hsol x hx).1, oneDimPosMode_apply]
      dsimp only [c]; rw [hv0]; field_simp [hα, hk_ne]
    have hsin : sin √μ ≠ 0 := by
      intro hs0
      rw [hs0, mul_zero, zero_add] at hbc_rel
      have hcos_ne : cos √μ ≠ 0 := by
        intro hc0; have := sin_sq_add_cos_sq √μ; rw [hs0, hc0] at this; norm_num at this
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hα) hk_ne) hcos_ne hbc_rel
    exact ⟨(eq_oneDimAlphaPos_iff_sin_cos_rel hsin).mpr hbc_rel, hsin, c, hc_ne, hu_eq⟩
  · rintro ⟨hbranch, hsin, c, hc_ne, hu_eq⟩
    have hrel := (eq_oneDimAlphaPos_iff_sin_cos_rel hsin).mp hbranch
    rw [hk2] at hrel
    exact isOneDimRobinEigenpair_congr
      (isOneDimRobinEigenpair_smul hc_ne (isOneDimRobinEigenpair_oneDimPosMode hα hμ hrel))
      hu_eq

/-- Complete characterization of positive-eigenvalue Robin eigenpairs when $\alpha > 0$. -/
theorem isOneDimRobinEigenpair_iff_of_alpha_pos {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α μ u ↔
      oneDimAlphaPlusPos √μ = α ∧ sin √μ ≠ 0 ∧
        ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimPosMode α μ x := by
  rw [isOneDimRobinEigenpair_iff_of_alpha_ne_zero_pos (ne_of_gt hα) hμ]
  constructor
  · rintro ⟨h1 | h2, hsin, hrest⟩
    · exact ⟨h1.symm, hsin, hrest⟩
    · linarith [oneDimAlphaMinusPos_neg (sqrt_pos.mpr hμ) hsin]
  · rintro ⟨h, hsin, hrest⟩
    exact ⟨Or.inl h.symm, hsin, hrest⟩

/-- Complete characterization of positive-eigenvalue Robin eigenpairs when $\alpha < 0$. -/
theorem isOneDimRobinEigenpair_iff_of_alpha_neg {α μ : ℝ} (hα : α < 0) (hμ : 0 < μ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α μ u ↔
      oneDimAlphaMinusPos √μ = α ∧ sin √μ ≠ 0 ∧
        ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimPosMode α μ x := by
  rw [isOneDimRobinEigenpair_iff_of_alpha_ne_zero_pos (ne_of_lt hα) hμ]
  constructor
  · rintro ⟨h1 | h2, hsin, hrest⟩
    · linarith [oneDimAlphaPlusPos_pos (sqrt_pos.mpr hμ) hsin]
    · exact ⟨h2.symm, hsin, hrest⟩
  · rintro ⟨h, hsin, hrest⟩
    exact ⟨Or.inr h.symm, hsin, hrest⟩

/-- Complete characterization of positive-eigenvalue Neumann ($\alpha = 0$) eigenpairs. -/
theorem isOneDimRobinEigenpair_iff_of_alpha_zero_pos {μ : ℝ} (hμ : 0 < μ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair 0 μ u ↔
      (∃ j : ℕ, 1 ≤ j ∧ μ = ((j : ℝ) * π) ^ 2) ∧
        ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * cos (√μ * x) := by
  have hk : 0 < √μ := sqrt_pos.mpr hμ
  have hk2 : √μ ^ 2 = μ := sq_sqrt (le_of_lt hμ)
  constructor
  · intro hu
    rw [isOneDimRobinEigenpair_iff] at hu
    rcases hu with ⟨hcd, ⟨x₀, hx₀, hux₀⟩, hode, hbc0, hbc1⟩
    have hsol := oneDimOde_eq_of_pos hμ hcd hode
    have hv0 : derivWithin u (Icc 0 1) 0 = 0 := by linarith
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      have hx := (hsol x₀ (Ioo_subset_Icc_self hx₀)).1
      rw [h0, hv0] at hx
      simp only [zero_mul, zero_div, add_zero] at hx
      exact hux₀ hx
    have hsin : sin √μ = 0 := by
      have hv1 := (hsol 1 ⟨zero_le_one, le_rfl⟩).2
      rw [hv0, mul_one, zero_mul, add_zero] at hv1
      rw [hv1, zero_mul, add_zero] at hbc1
      exact (mul_eq_zero.mp hbc1).resolve_left (mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hk)) hu0_ne)
    rcases sin_eq_zero_iff.mp hsin with ⟨n, hn⟩
    have hn_pos : 0 < n := by
      by_contra hle; push Not at hle
      have h1 : (n : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith [mul_nonpos_of_nonpos_of_nonneg h1 (le_of_lt pi_pos)]
    refine ⟨⟨n.toNat, by omega, ?_⟩, u 0, hu0_ne, fun x hx ↦ by simpa [hv0] using (hsol x hx).1⟩
    have hnat : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hn_pos)
    rw [hnat, hn, hk2]
  · rintro ⟨⟨j, _, hμj⟩, c, hc_ne, hu_eq⟩
    have hsin : sin √μ = 0 := by
      rw [hμj, sqrt_sq (mul_nonneg (Nat.cast_nonneg j) (le_of_lt pi_pos)), sin_nat_mul_pi]
    have hcos : IsOneDimRobinEigenpair 0 μ (fun x ↦ cos (√μ * x)) := by
      refine isOneDimRobinEigenpair_of_hasDerivAt (g' := fun x ↦ -√μ * sin (√μ * x))
        (by fun_prop) (by simp) (hasDerivAt_cos_mul √μ) ?_ (by simp) (by simp [hsin])
      intro x
      refine ((hasDerivAt_sin_mul √μ x).const_mul (-√μ)).congr_deriv ?_
      rw [show -√μ * (√μ * cos (√μ * x)) = -(√μ ^ 2 * cos (√μ * x)) by ring, hk2]; ring
    exact isOneDimRobinEigenpair_congr (isOneDimRobinEigenpair_smul hc_ne hcos) hu_eq

/-- Complete characterization of zero-eigenvalue ($\mu = 0$) Robin eigenpairs. -/
theorem isOneDimRobinEigenpair_iff_of_mu_zero (α : ℝ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α 0 u ↔
      (α = 0 ∧ ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c) ∨
        (α = -2 ∧ ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimCritZeroMode x) := by
  constructor
  · intro hu
    rw [isOneDimRobinEigenpair_iff] at hu
    rcases hu with ⟨hcd, ⟨x₀, hx₀, hux₀⟩, hode, hbc0, hbc1⟩
    have hsol := oneDimOde_eq_of_zero hcd hode
    have hv0 : derivWithin u (Icc 0 1) 0 = α * u 0 := by linarith
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      have hx := (hsol x₀ (Ioo_subset_Icc_self hx₀)).1
      rw [hv0, h0] at hx
      simp only [mul_zero, zero_mul, add_zero] at hx
      exact hux₀ hx
    rcases hsol 1 ⟨zero_le_one, le_rfl⟩ with ⟨hu1, hv1⟩
    rw [hv1, hu1, hv0] at hbc1
    have hα_cases : α = 0 ∨ α = -2 := by
      rcases mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : α * (α + 2) * u 0 = 0)).resolve_right
        hu0_ne) with h0 | h2
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases hα_cases with rfl | rfl
    · exact Or.inl ⟨rfl, u 0, hu0_ne, fun x hx ↦ by simpa [hv0] using (hsol x hx).1⟩
    · refine Or.inr ⟨rfl, u 0, hu0_ne, fun x hx ↦ ?_⟩
      rw [(hsol x hx).1, hv0, oneDimCritZeroMode_apply]; ring
  · rintro (⟨rfl, c, hc_ne, hu_eq⟩ | ⟨rfl, c, hc_ne, hu_eq⟩)
    · have h1 : IsOneDimRobinEigenpair 0 0 (fun _ ↦ (1 : ℝ)) :=
        isOneDimRobinEigenpair_of_hasDerivAt (g' := fun _ ↦ 0) contDiff_const one_ne_zero
          (fun x ↦ hasDerivAt_const x 1) (fun x ↦ by simpa using hasDerivAt_const x (0 : ℝ))
          (by norm_num) (by norm_num)
      exact isOneDimRobinEigenpair_congr (isOneDimRobinEigenpair_smul hc_ne h1)
        fun x hx ↦ by simpa using hu_eq x hx
    · have hfun : oneDimCritZeroMode = fun x ↦ 1 - 2 * x := funext oneDimCritZeroMode_apply
      have h2 : IsOneDimRobinEigenpair (-2) 0 oneDimCritZeroMode := by
        refine isOneDimRobinEigenpair_of_hasDerivAt (g' := fun _ ↦ -2)
          (by rw [hfun]; fun_prop) (by rw [oneDimCritZeroMode_apply]; norm_num)
          (fun x ↦ (((hasDerivAt_const x (1 : ℝ)).sub
            ((hasDerivAt_id x).const_mul 2)).congr_of_eventuallyEq
            (Eventually.of_forall oneDimCritZeroMode_apply)).congr_deriv (by ring))
          (fun x ↦ by simpa using hasDerivAt_const x (-2 : ℝ))
          (by rw [oneDimCritZeroMode_apply]; norm_num)
          (by rw [oneDimCritZeroMode_apply]; norm_num)
      exact isOneDimRobinEigenpair_congr (isOneDimRobinEigenpair_smul hc_ne h2) hu_eq

private lemma isOneDimRobinEigenpair_oneDimNegMode {α μ : ℝ} (hα : α < 0) (hμ : μ < 0)
    (hbranch : oneDimAlphaPlusNeg μ = α ∨ oneDimAlphaMinusNeg μ = α) :
    IsOneDimRobinEigenpair α μ (oneDimNegMode α μ) := by
  have hκ : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hκ2 : √(-μ) ^ 2 = -μ := sq_sqrt (le_of_lt (neg_pos.mpr hμ))
  have hden_ne : α - √(-μ) ≠ 0 := by linarith
  set r := (α + √(-μ)) / (α - √(-μ))
  have hfun : oneDimNegMode α μ = fun x ↦ exp (-√(-μ) * x) - r * exp (√(-μ) * x) :=
    funext (oneDimNegMode_apply α μ)
  have hrel_sq : ((α + √(-μ)) * exp √(-μ)) ^ 2 = (α - √(-μ)) ^ 2 := by
    have hexp_gt1 : 1 < exp √(-μ) := one_lt_exp_iff.mpr hκ
    rcases hbranch with h1 | h2
    · rw [oneDimAlphaPlusNeg_def, tanh_half_eq_exp_div] at h1
      have hne : exp √(-μ) + 1 ≠ 0 := by linarith
      have hlin : (α + √(-μ)) * exp √(-μ) = -(α - √(-μ)) := by
        have hmul := congrArg (· * (exp √(-μ) + 1)) h1
        field_simp [hne] at hmul; linarith
      rw [hlin, neg_sq]
    · rw [oneDimAlphaMinusNeg_def, coth_half_eq_exp_div] at h2
      have hne : exp √(-μ) - 1 ≠ 0 := by linarith
      have hlin : (α + √(-μ)) * exp √(-μ) = α - √(-μ) := by
        have hmul := congrArg (· * (exp √(-μ) - 1)) h2
        field_simp [hne] at hmul; linarith
      rw [hlin]
  refine isOneDimRobinEigenpair_of_hasDerivAt
    (g' := fun x ↦ -√(-μ) * exp (-√(-μ) * x) - r * √(-μ) * exp (√(-μ) * x))
    (by rw [hfun]; fun_prop) ?_ ?_ ?_ ?_ ?_
  · rw [oneDimNegMode_apply]
    have h0 : exp (-√(-μ) * 0) - r * exp (√(-μ) * 0) = -2 * √(-μ) / (α - √(-μ)) := by
      simp only [mul_zero, exp_zero, mul_one, r]; field_simp [hden_ne]; ring
    rw [h0]; exact div_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt hκ)) hden_ne
  · intro x
    refine (((hasDerivAt_exp_mul (-√(-μ)) x).sub
      ((hasDerivAt_exp_mul √(-μ) x).const_mul r)).congr_of_eventuallyEq
      (Eventually.of_forall (oneDimNegMode_apply α μ))).congr_deriv (by ring)
  · intro x
    refine (((hasDerivAt_exp_mul (-√(-μ)) x).const_mul (-√(-μ))).sub
      ((hasDerivAt_exp_mul √(-μ) x).const_mul (r * √(-μ)))).congr_deriv ?_
    rw [oneDimNegMode_apply]
    have h1 : -√(-μ) * (-√(-μ) * exp (-√(-μ) * x)) -
        r * √(-μ) * (√(-μ) * exp (√(-μ) * x)) =
        √(-μ) ^ 2 * (exp (-√(-μ) * x) - r * exp (√(-μ) * x)) := by ring
    rw [h1, hκ2]
  · rw [oneDimNegMode_apply]; simp only [mul_zero, exp_zero, mul_one, r]
    field_simp [hden_ne]; ring
  · rw [oneDimNegMode_apply]; simp only [mul_one, r, exp_neg]
    have hexp_ne : exp √(-μ) ≠ 0 := exp_ne_zero _
    field_simp [hden_ne, hexp_ne]; nlinarith [hrel_sq]

/-- Complete characterization of negative-eigenvalue ($\mu < 0$) Robin eigenpairs. -/
theorem isOneDimRobinEigenpair_iff_of_mu_neg {μ : ℝ} (hμ : μ < 0) (α : ℝ) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α μ u ↔
      ((α < 0 ∧ oneDimAlphaPlusNeg μ = α) ∨ (α < -2 ∧ oneDimAlphaMinusNeg μ = α)) ∧
        ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimNegMode α μ x := by
  have hκ : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have h2κ : 2 * √(-μ) ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt hκ)
  constructor
  · intro hu
    rw [isOneDimRobinEigenpair_iff] at hu
    rcases hu with ⟨hcd, ⟨x₀, hx₀, hux₀⟩, hode, hbc0, hbc1⟩
    have hsol := oneDimOde_eq_of_neg hμ hcd hode
    have hv0 : derivWithin u (Icc 0 1) 0 = α * u 0 := by linarith
    have hu0_ne : u 0 ≠ 0 := by
      intro h0
      have hx := (hsol x₀ (Ioo_subset_Icc_self hx₀)).1
      rw [hv0, h0] at hx
      simp only [mul_zero, sub_self, add_zero, zero_div, zero_mul] at hx
      exact hux₀ hx
    rcases hsol 1 ⟨zero_le_one, le_rfl⟩ with ⟨hu1, hv1⟩
    rw [hu1, hv1, hv0] at hbc1
    simp only [mul_one, exp_neg] at hbc1
    have hexp_ne : exp √(-μ) ≠ 0 := exp_ne_zero _
    have hsq_eq : ((α + √(-μ)) * exp √(-μ)) ^ 2 = (α - √(-μ)) ^ 2 := by
      have hfac :
          -√(-μ) * ((√(-μ) * u 0 - α * u 0) / (2 * √(-μ))) * (exp √(-μ))⁻¹ +
              √(-μ) * ((√(-μ) * u 0 + α * u 0) / (2 * √(-μ))) * exp √(-μ) +
              α * (((√(-μ) * u 0 - α * u 0) / (2 * √(-μ))) * (exp √(-μ))⁻¹ +
                ((√(-μ) * u 0 + α * u 0) / (2 * √(-μ))) * exp √(-μ)) =
            (u 0 / (2 * √(-μ) * exp √(-μ))) *
              (((α + √(-μ)) * exp √(-μ)) ^ 2 - (α - √(-μ)) ^ 2) := by
        field_simp [h2κ, hexp_ne]; ring
      rw [hfac, mul_eq_zero] at hbc1
      linarith [hbc1.resolve_left (div_ne_zero hu0_ne (mul_ne_zero h2κ hexp_ne))]
    have hexp_gt1 : 1 < exp √(-μ) := one_lt_exp_iff.mpr hκ
    have hbranch : (α < 0 ∧ oneDimAlphaPlusNeg μ = α) ∨ (α < -2 ∧ oneDimAlphaMinusNeg μ = α) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hminus | hplus
      · have heq : oneDimAlphaMinusNeg μ = α := by
          rw [oneDimAlphaMinusNeg_def, coth_half_eq_exp_div]
          have hne : exp √(-μ) - 1 ≠ 0 := by linarith
          field_simp [hne]; linarith
        exact Or.inr ⟨heq ▸ oneDimAlphaMinusNeg_lt_neg_two hμ, heq⟩
      · have heq : oneDimAlphaPlusNeg μ = α := by
          rw [oneDimAlphaPlusNeg_def, tanh_half_eq_exp_div]
          have hne : exp √(-μ) + 1 ≠ 0 := by linarith
          field_simp [hne]; linarith
        exact Or.inl ⟨heq ▸ oneDimAlphaPlusNeg_neg hμ, heq⟩
    have hα_neg : α < 0 := by rcases hbranch with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hden_ne : α - √(-μ) ≠ 0 := by linarith
    refine ⟨hbranch, (√(-μ) * u 0 - α * u 0) / (2 * √(-μ)),
      div_ne_zero (by rw [show √(-μ) * u 0 - α * u 0 = (√(-μ) - α) * u 0 by ring]
                      exact mul_ne_zero (by linarith) hu0_ne) h2κ, fun x hx ↦ ?_⟩
    rw [(hsol x hx).1, hv0, oneDimNegMode_apply]
    field_simp [h2κ, hden_ne]; ring
  · rintro ⟨hbranch, c, hc_ne, hu_eq⟩
    have hα_neg : α < 0 := by rcases hbranch with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have hb : oneDimAlphaPlusNeg μ = α ∨ oneDimAlphaMinusNeg μ = α := by
      rcases hbranch with ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact isOneDimRobinEigenpair_congr
      (isOneDimRobinEigenpair_smul hc_ne (isOneDimRobinEigenpair_oneDimNegMode hα_neg hμ hb))
      hu_eq

/-! ## Section 2: Ordered Enumeration of Eigenvalues and Eigenfunctions -/

private noncomputable def posPlusRoot (α : ℝ) (j : ℕ) : ℝ :=
  if h : 0 < α then (existsUnique_oneDimAlphaPlusPos_eq j h).exists.choose else 0

private lemma posPlusRoot_spec {α : ℝ} (hα : 0 < α) (j : ℕ) :
    posPlusRoot α j ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π) ∧
      oneDimAlphaPlusPos (posPlusRoot α j) = α := by
  simp only [posPlusRoot, hα, ↓reduceDIte]
  exact (existsUnique_oneDimAlphaPlusPos_eq j hα).exists.choose_spec

private lemma posPlusRoot_unique {α k : ℝ} (hα : 0 < α) {j : ℕ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) (heq : oneDimAlphaPlusPos k = α) :
    k = posPlusRoot α j :=
  (existsUnique_oneDimAlphaPlusPos_eq j hα).unique ⟨hk, heq⟩ (posPlusRoot_spec hα j)

private noncomputable def posMinusRoot (α : ℝ) (j : ℕ) : ℝ :=
  if h : α < 0 then
    if hj : j = 0 then
      if h2 : -2 < α then (existsUnique_oneDimAlphaMinusPos_eq_zero h2 h).exists.choose else 0
    else (existsUnique_oneDimAlphaMinusPos_eq_of_pos (Nat.pos_of_ne_zero hj) h).exists.choose
  else 0

private lemma posMinusRoot_spec_zero {α : ℝ} (hα1 : -2 < α) (hα2 : α < 0) :
    posMinusRoot α 0 ∈ Ioo (0 : ℝ) π ∧ oneDimAlphaMinusPos (posMinusRoot α 0) = α := by
  simp only [posMinusRoot, hα2, hα1, ↓reduceDIte]
  exact (existsUnique_oneDimAlphaMinusPos_eq_zero hα1 hα2).exists.choose_spec

private lemma posMinusRoot_unique_zero {α k : ℝ} (hα1 : -2 < α) (hα2 : α < 0)
    (hk : k ∈ Ioo (0 : ℝ) π) (heq : oneDimAlphaMinusPos k = α) :
    k = posMinusRoot α 0 :=
  (existsUnique_oneDimAlphaMinusPos_eq_zero hα1 hα2).unique ⟨hk, heq⟩
    (posMinusRoot_spec_zero hα1 hα2)

private lemma posMinusRoot_spec_pos {α : ℝ} (hα : α < 0) {j : ℕ} (hj : 1 ≤ j) :
    posMinusRoot α j ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π) ∧
      oneDimAlphaMinusPos (posMinusRoot α j) = α := by
  have hj0 : j ≠ 0 := by omega
  simp only [posMinusRoot, hα, hj0, ↓reduceDIte]
  exact (existsUnique_oneDimAlphaMinusPos_eq_of_pos (Nat.pos_of_ne_zero hj0) hα).exists.choose_spec

private lemma posMinusRoot_unique_pos {α k : ℝ} (hα : α < 0) {j : ℕ} (hj : 1 ≤ j)
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) (heq : oneDimAlphaMinusPos k = α) :
    k = posMinusRoot α j :=
  (existsUnique_oneDimAlphaMinusPos_eq_of_pos hj hα).unique ⟨hk, heq⟩
    (posMinusRoot_spec_pos hα hj)

private noncomputable def negPlusRoot (α : ℝ) : ℝ :=
  if h : α < 0 then (existsUnique_oneDimAlphaPlusNeg_eq h).exists.choose else 0

private lemma negPlusRoot_spec {α : ℝ} (hα : α < 0) :
    negPlusRoot α < 0 ∧ oneDimAlphaPlusNeg (negPlusRoot α) = α := by
  simp only [negPlusRoot, hα, ↓reduceDIte]
  exact (existsUnique_oneDimAlphaPlusNeg_eq hα).exists.choose_spec

private lemma negPlusRoot_unique {α μ : ℝ} (hα : α < 0)
    (hμ : μ < 0) (heq : oneDimAlphaPlusNeg μ = α) :
    μ = negPlusRoot α :=
  (existsUnique_oneDimAlphaPlusNeg_eq hα).unique ⟨hμ, heq⟩ (negPlusRoot_spec hα)

private noncomputable def negMinusRoot (α : ℝ) : ℝ :=
  if h : α < -2 then (existsUnique_oneDimAlphaMinusNeg_eq h).exists.choose else 0

private lemma negMinusRoot_spec {α : ℝ} (hα : α < -2) :
    negMinusRoot α < 0 ∧ oneDimAlphaMinusNeg (negMinusRoot α) = α := by
  simp only [negMinusRoot, hα, ↓reduceDIte]
  exact (existsUnique_oneDimAlphaMinusNeg_eq hα).exists.choose_spec

private lemma negMinusRoot_unique {α μ : ℝ} (hα : α < -2)
    (hμ : μ < 0) (heq : oneDimAlphaMinusNeg μ = α) :
    μ = negMinusRoot α :=
  (existsUnique_oneDimAlphaMinusNeg_eq hα).unique ⟨hμ, heq⟩ (negMinusRoot_spec hα)

private lemma negPlusRoot_lt_negMinusRoot {α : ℝ} (hα : α < -2) :
    negPlusRoot α < negMinusRoot α := by
  have h1 := negPlusRoot_spec (by linarith : α < 0)
  have h2 := negMinusRoot_spec hα
  by_contra hle; push Not at hle
  have hmono := strictMonoOn_oneDimAlphaMinusNeg.monotoneOn h2.1 h1.1 hle
  linarith [oneDimAlphaMinusNeg_lt_oneDimAlphaPlusNeg h1.1, h1.2, h2.2]

/-- The $m$-th eigenvalue $\mu_m(\alpha)$ ($m \ge 1$) of the one-dimensional Robin problem (2.1)
on $(0, 1)$, ordered strictly increasingly (with junk value $0$ at $m = 0$). -/
noncomputable def oneDimRobinEigenvalue (α : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if 0 < α then (posPlusRoot α (m - 1)) ^ 2
  else if α = 0 then (((m : ℝ) - 1) * π) ^ 2
  else if m = 1 then negPlusRoot α
  else if m = 2 then
    if -2 < α then (posMinusRoot α 0) ^ 2
    else if α = -2 then 0
    else negMinusRoot α
  else (posMinusRoot α (m - 2)) ^ 2

@[simp]
theorem oneDimRobinEigenvalue_zero (α : ℝ) :
    oneDimRobinEigenvalue α 0 = 0 := by
  simp [oneDimRobinEigenvalue]

/-- The explicit eigenfunction generator corresponding to `oneDimRobinEigenvalue α m` across all
five parameter regimes of Proposition 2.1(c). -/
noncomputable def oneDimRobinMode (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if α = 0 then oneDimZeroAlphaMode m x
  else if α = -2 ∧ m = 2 then oneDimCritZeroMode x
  else if oneDimRobinEigenvalue α m < 0 then
    oneDimNegMode α (oneDimRobinEigenvalue α m) x
  else
    oneDimPosMode α (oneDimRobinEigenvalue α m) x

theorem oneDimRobinMode_apply (α : ℝ) (m : ℕ) (x : ℝ) :
    oneDimRobinMode α m x =
      if α = 0 then oneDimZeroAlphaMode m x
      else if α = -2 ∧ m = 2 then oneDimCritZeroMode x
      else if oneDimRobinEigenvalue α m < 0 then
        oneDimNegMode α (oneDimRobinEigenvalue α m) x
      else
        oneDimPosMode α (oneDimRobinEigenvalue α m) x := by
  rfl

private lemma oneDimRobinEigenvalue_of_alpha_pos {α : ℝ} (hα : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    oneDimRobinEigenvalue α m = (posPlusRoot α (m - 1)) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  simp [oneDimRobinEigenvalue, hm0, hα]

private lemma oneDimRobinEigenvalue_of_alpha_zero {m : ℕ} (hm : 1 ≤ m) :
    oneDimRobinEigenvalue 0 m = (((m : ℝ) - 1) * π) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  simp [oneDimRobinEigenvalue, hm0]

private lemma oneDimRobinEigenvalue_one_of_alpha_neg {α : ℝ} (hα : α < 0) :
    oneDimRobinEigenvalue α 1 = negPlusRoot α := by
  simp [oneDimRobinEigenvalue, not_lt.mpr (le_of_lt hα), ne_of_lt hα]

private lemma oneDimRobinEigenvalue_two_of_Ioo {α : ℝ} (hα1 : -2 < α) (hα2 : α < 0) :
    oneDimRobinEigenvalue α 2 = (posMinusRoot α 0) ^ 2 := by
  simp [oneDimRobinEigenvalue, not_lt.mpr (le_of_lt hα2), ne_of_lt hα2, hα1]

private lemma oneDimRobinEigenvalue_two_of_neg_two :
    oneDimRobinEigenvalue (-2) 2 = 0 := by
  norm_num [oneDimRobinEigenvalue]

private lemma oneDimRobinEigenvalue_two_of_lt_neg_two {α : ℝ} (hα : α < -2) :
    oneDimRobinEigenvalue α 2 = negMinusRoot α := by
  simp [oneDimRobinEigenvalue, not_lt.mpr (by linarith : α ≤ 0), (by linarith : α ≠ 0),
    not_lt.mpr (le_of_lt hα), ne_of_lt hα]

private lemma oneDimRobinEigenvalue_ge_three_of_alpha_neg {α : ℝ} (hα : α < 0)
    {m : ℕ} (hm : 3 ≤ m) :
    oneDimRobinEigenvalue α m = (posMinusRoot α (m - 2)) ^ 2 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  have hm2 : m ≠ 2 := by omega
  simp [oneDimRobinEigenvalue, hm0, hm1, hm2, not_lt.mpr (le_of_lt hα), ne_of_lt hα]

private lemma sq_lt_sq_of_mem_Ioo_nat_mul_pi {j : ℕ} {k : ℝ}
    (hk : k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π)) :
    (j : ℝ) ^ 2 * π ^ 2 < k ^ 2 ∧ k ^ 2 < ((j : ℝ) + 1) ^ 2 * π ^ 2 := by
  have h0 : 0 ≤ (j : ℝ) * π := mul_nonneg (Nat.cast_nonneg j) (le_of_lt pi_pos)
  have hk_pos : 0 < k := lt_of_le_of_lt h0 hk.1
  exact ⟨by nlinarith [hk.1, show ((j : ℝ) * π) ^ 2 = (j : ℝ) ^ 2 * π ^ 2 by ring],
         by nlinarith [hk.2, show (((j : ℝ) + 1) * π) ^ 2 = ((j : ℝ) + 1) ^ 2 * π ^ 2 by ring]⟩

private lemma oneDimRobinEigenvalue_bounds_of_alpha_pos {α : ℝ} (hα : 0 < α)
    {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) - 1) ^ 2 * π ^ 2 < oneDimRobinEigenvalue α m ∧
      oneDimRobinEigenvalue α m < (m : ℝ) ^ 2 * π ^ 2 := by
  rw [oneDimRobinEigenvalue_of_alpha_pos hα hm]
  have hsq := sq_lt_sq_of_mem_Ioo_nat_mul_pi (posPlusRoot_spec hα (m - 1)).1
  rw [Nat.cast_sub hm, Nat.cast_one] at hsq
  simpa [sub_add_cancel] using hsq

private lemma oneDimRobinEigenvalue_bounds_of_Ioo {α : ℝ} (hα1 : -2 < α) (hα2 : α < 0)
    {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) - 2) ^ 2 * π ^ 2 < oneDimRobinEigenvalue α m ∧
      oneDimRobinEigenvalue α m < ((m : ℝ) - 1) ^ 2 * π ^ 2 := by
  by_cases hm2 : m = 2
  · subst hm2
    rw [oneDimRobinEigenvalue_two_of_Ioo hα1 hα2]
    have hspec := (posMinusRoot_spec_zero hα1 hα2).1
    norm_num
    exact ⟨sq_pos_of_pos hspec.1, by nlinarith [hspec.1, hspec.2]⟩
  · rw [oneDimRobinEigenvalue_ge_three_of_alpha_neg hα2 (by omega)]
    have hsq := sq_lt_sq_of_mem_Ioo_nat_mul_pi (posMinusRoot_spec_pos hα2 (by omega : 1 ≤ m - 2)).1
    rw [Nat.cast_sub hm, Nat.cast_ofNat] at hsq
    rwa [show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] at hsq

private lemma oneDimRobinEigenvalue_bounds_of_le_neg_two {α : ℝ} (hα : α ≤ -2)
    {m : ℕ} (hm : 3 ≤ m) :
    ((m : ℝ) - 2) ^ 2 * π ^ 2 < oneDimRobinEigenvalue α m ∧
      oneDimRobinEigenvalue α m < ((m : ℝ) - 1) ^ 2 * π ^ 2 := by
  have hα_neg : α < 0 := by linarith
  rw [oneDimRobinEigenvalue_ge_three_of_alpha_neg hα_neg hm]
  have hsq := sq_lt_sq_of_mem_Ioo_nat_mul_pi (posMinusRoot_spec_pos hα_neg (by omega : 1 ≤ m - 2)).1
  rw [Nat.cast_sub (by omega : 2 ≤ m), Nat.cast_ofNat] at hsq
  rwa [show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] at hsq

private lemma oneDimRobinEigenvalue_lt_succ (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    oneDimRobinEigenvalue α m < oneDimRobinEigenvalue α (m + 1) := by
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · by_cases hm1 : m = 1
    · subst hm1
      rw [oneDimRobinEigenvalue_one_of_alpha_neg hα_neg]
      have h1 := (negPlusRoot_spec hα_neg).1
      rcases lt_trichotomy α (-2) with hlt | rfl | hgt
      · rw [oneDimRobinEigenvalue_two_of_lt_neg_two hlt]; exact negPlusRoot_lt_negMinusRoot hlt
      · rw [oneDimRobinEigenvalue_two_of_neg_two]; exact h1
      · rw [oneDimRobinEigenvalue_two_of_Ioo hgt hα_neg]
        linarith [sq_pos_of_pos (posMinusRoot_spec_zero hgt hα_neg).1.1]
    · by_cases hm2 : m = 2
      · subst hm2
        rcases lt_trichotomy α (-2) with hlt | rfl | hgt
        · rw [oneDimRobinEigenvalue_two_of_lt_neg_two hlt]
          have hb := (oneDimRobinEigenvalue_bounds_of_le_neg_two (le_of_lt hlt) (le_refl 3)).1
          norm_num at hb
          linarith [(negMinusRoot_spec hlt).1, sq_pos_of_pos pi_pos]
        · rw [oneDimRobinEigenvalue_two_of_neg_two]
          have hb := (oneDimRobinEigenvalue_bounds_of_le_neg_two le_rfl (le_refl 3)).1
          norm_num at hb
          linarith [sq_pos_of_pos pi_pos]
        · have hb2 := (oneDimRobinEigenvalue_bounds_of_Ioo hgt hα_neg (le_refl 2)).2
          have hb3 := (oneDimRobinEigenvalue_bounds_of_Ioo hgt hα_neg (by omega : 2 ≤ 3)).1
          norm_num at hb2 hb3; linarith
      · have hm3 : 3 ≤ m := by omega
        rcases le_or_gt α (-2) with hle | hgt
        · have hb1 := (oneDimRobinEigenvalue_bounds_of_le_neg_two hle hm3).2
          have hb2 := (oneDimRobinEigenvalue_bounds_of_le_neg_two hle (by omega : 3 ≤ m + 1)).1
          push_cast at hb2; linarith
        · have hb1 := (oneDimRobinEigenvalue_bounds_of_Ioo hgt hα_neg (by omega : 2 ≤ m)).2
          have hb2 := (oneDimRobinEigenvalue_bounds_of_Ioo hgt hα_neg (by omega : 2 ≤ m + 1)).1
          push_cast at hb2; linarith
  · rw [oneDimRobinEigenvalue_of_alpha_zero hm,
      oneDimRobinEigenvalue_of_alpha_zero (by omega : 1 ≤ m + 1)]
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast
    have h0 : 0 ≤ ((m : ℝ) - 1) * π := mul_nonneg (by linarith) (le_of_lt pi_pos)
    have hlt : ((m : ℝ) - 1) * π < ((m : ℝ) + 1 - 1) * π := by nlinarith [pi_pos]
    nlinarith
  · have hb1 := (oneDimRobinEigenvalue_bounds_of_alpha_pos hα_pos hm).2
    have hb2 := (oneDimRobinEigenvalue_bounds_of_alpha_pos hα_pos (by omega : 1 ≤ m + 1)).1
    push_cast at hb2; linarith

/-- The sequence $m \mapsto \mu_m(\alpha)$ is strictly increasing on $\{m \in \mathbb{N} \mid
m \ge 1\}$. -/
theorem oneDimRobinEigenvalue_strictMonoOn (α : ℝ) :
    StrictMonoOn (oneDimRobinEigenvalue α) (Ici 1) := by
  intro m₁ hm₁ m₂ _ hlt
  have h1 : 1 ≤ m₁ := hm₁
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  induction k with
  | zero => exact oneDimRobinEigenvalue_lt_succ α h1
  | succ k ih =>
    have hstep := oneDimRobinEigenvalue_lt_succ α (by omega : 1 ≤ m₁ + k + 1)
    exact lt_trans (ih (show 1 ≤ m₁ + k + 1 by omega) (by omega))
      (by simpa [Nat.add_assoc] using hstep)

/-- As $m \to \infty$, the one-dimensional Robin eigenvalues diverge to $+\infty$. -/
theorem tendsto_oneDimRobinEigenvalue_atTop (α : ℝ) :
    Tendsto (oneDimRobinEigenvalue α) atTop atTop := by
  have hbase : Tendsto (fun m : ℕ ↦ ((m : ℝ) - 2) ^ 2 * π ^ 2) atTop atTop :=
    Tendsto.atTop_mul_const (sq_pos_of_pos pi_pos)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hm_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · rcases le_or_gt α (-2) with hle | hgt
    · exact le_of_lt (oneDimRobinEigenvalue_bounds_of_le_neg_two hle hm).1
    · exact le_of_lt (oneDimRobinEigenvalue_bounds_of_Ioo hgt hα_neg (by omega : 2 ≤ m)).1
  · rw [oneDimRobinEigenvalue_of_alpha_zero (by omega : 1 ≤ m)]
    have hsq : ((m : ℝ) - 2) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos pi_pos]
  · have hb := (oneDimRobinEigenvalue_bounds_of_alpha_pos hα_pos (by omega : 1 ≤ m)).1
    have hsq : ((m : ℝ) - 2) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos pi_pos]

/-! ## Section 3: Proposition 2.1 (a), (b), (c) and Spectral Completeness -/

/-- **Proposition 2.1(a)**: Exact sign structure of the lowest eigenvalues and exact interval
localization of all positive eigenvalues across all five parameter regimes of $\alpha$. -/
theorem proposition_2_1_a (α : ℝ) :
    (0 < α → 0 < oneDimRobinEigenvalue α 1) ∧
    (α = 0 → oneDimRobinEigenvalue α 1 = 0) ∧
    (-2 < α → α < 0 → oneDimRobinEigenvalue α 1 < 0 ∧ 0 < oneDimRobinEigenvalue α 2) ∧
    (α = -2 → oneDimRobinEigenvalue α 1 < 0 ∧ oneDimRobinEigenvalue α 2 = 0) ∧
    (α < -2 → oneDimRobinEigenvalue α 2 < 0 ∧ 0 < oneDimRobinEigenvalue α 3) ∧
    (0 < α → ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) - 1) ^ 2 * π ^ 2 < oneDimRobinEigenvalue α m ∧
        oneDimRobinEigenvalue α m < (m : ℝ) ^ 2 * π ^ 2) ∧
    (α = 0 → ∀ m : ℕ, 1 ≤ m → oneDimRobinEigenvalue α m = ((m : ℝ) - 1) ^ 2 * π ^ 2) ∧
    (-2 < α → α < 0 → ∀ m : ℕ, 2 ≤ m →
      ((m : ℝ) - 2) ^ 2 * π ^ 2 < oneDimRobinEigenvalue α m ∧
        oneDimRobinEigenvalue α m < ((m : ℝ) - 1) ^ 2 * π ^ 2) ∧
    (α ≤ -2 → ∀ m : ℕ, 3 ≤ m →
      ((m : ℝ) - 2) ^ 2 * π ^ 2 < oneDimRobinEigenvalue α m ∧
        oneDimRobinEigenvalue α m < ((m : ℝ) - 1) ^ 2 * π ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hα
    have hb := (oneDimRobinEigenvalue_bounds_of_alpha_pos hα le_rfl).1
    norm_num at hb; exact hb
  · rintro rfl; simp [oneDimRobinEigenvalue_of_alpha_zero le_rfl]
  · intro hα1 hα2
    rw [oneDimRobinEigenvalue_one_of_alpha_neg hα2, oneDimRobinEigenvalue_two_of_Ioo hα1 hα2]
    exact ⟨(negPlusRoot_spec hα2).1, sq_pos_of_pos (posMinusRoot_spec_zero hα1 hα2).1.1⟩
  · rintro rfl
    rw [oneDimRobinEigenvalue_one_of_alpha_neg (by norm_num), oneDimRobinEigenvalue_two_of_neg_two]
    exact ⟨(negPlusRoot_spec (by norm_num)).1, rfl⟩
  · intro hα
    rw [oneDimRobinEigenvalue_two_of_lt_neg_two hα]
    have hb := (oneDimRobinEigenvalue_bounds_of_le_neg_two (le_of_lt hα) le_rfl).1
    norm_num at hb
    exact ⟨(negMinusRoot_spec hα).1, lt_trans (sq_pos_of_pos pi_pos) hb⟩
  · exact fun hα _ hm ↦ oneDimRobinEigenvalue_bounds_of_alpha_pos hα hm
  · rintro rfl m hm; rw [oneDimRobinEigenvalue_of_alpha_zero hm]; ring
  · exact fun hα1 hα2 _ hm ↦ oneDimRobinEigenvalue_bounds_of_Ioo hα1 hα2 hm
  · exact fun hα _ hm ↦ oneDimRobinEigenvalue_bounds_of_le_neg_two hα hm

/-- **Proposition 2.1(b)**: Characteristic branch equations satisfied by the eigenvalues
$\mu_m(\alpha)$ for $\alpha > 0$, $\alpha = 0$, and $\alpha < 0$ (with $\sin \sqrt{\mu_m} \neq 0$
guarded on the oscillatory branches and the critical zero mode $\alpha = -2, \mu_2 = 0$
separated). -/
theorem proposition_2_1_b (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (0 < α →
      0 < oneDimRobinEigenvalue α m ∧
        sin √(oneDimRobinEigenvalue α m) ≠ 0 ∧
        oneDimAlphaPlusPos √(oneDimRobinEigenvalue α m) = α) ∧
    (α = 0 → oneDimRobinEigenvalue α m = ((m : ℝ) - 1) ^ 2 * π ^ 2) ∧
    (α < 0 →
      (0 < oneDimRobinEigenvalue α m ∧
          sin √(oneDimRobinEigenvalue α m) ≠ 0 ∧
          oneDimAlphaMinusPos √(oneDimRobinEigenvalue α m) = α) ∨
        (oneDimRobinEigenvalue α m = 0 ∧ α = -2 ∧ m = 2) ∨
        (oneDimRobinEigenvalue α m < 0 ∧
          (oneDimAlphaPlusNeg (oneDimRobinEigenvalue α m) = α ∨
            oneDimAlphaMinusNeg (oneDimRobinEigenvalue α m) = α))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hα
    have hμ := oneDimRobinEigenvalue_of_alpha_pos hα hm
    have hspec := posPlusRoot_spec hα (m - 1)
    have hk_pos : 0 < posPlusRoot α (m - 1) := pos_of_mem_Ioo_nat_mul_pi hspec.1
    have hsqrt : √(oneDimRobinEigenvalue α m) = posPlusRoot α (m - 1) := by
      rw [hμ, sqrt_sq (le_of_lt hk_pos)]
    exact ⟨hμ ▸ sq_pos_of_pos hk_pos, hsqrt ▸ sin_ne_zero_of_mem_Ioo_nat_mul_pi hspec.1,
      hsqrt ▸ hspec.2⟩
  · rintro rfl; rw [oneDimRobinEigenvalue_of_alpha_zero hm]; ring
  · intro hα
    by_cases hm1 : m = 1
    · subst hm1
      have hμ := oneDimRobinEigenvalue_one_of_alpha_neg hα
      have hspec := negPlusRoot_spec hα
      exact Or.inr (Or.inr ⟨hμ ▸ hspec.1, Or.inl (hμ ▸ hspec.2)⟩)
    · by_cases hm2 : m = 2
      · subst hm2
        rcases lt_trichotomy α (-2) with hlt | rfl | hgt
        · have hμ := oneDimRobinEigenvalue_two_of_lt_neg_two hlt
          have hspec := negMinusRoot_spec hlt
          exact Or.inr (Or.inr ⟨hμ ▸ hspec.1, Or.inr (hμ ▸ hspec.2)⟩)
        · exact Or.inr (Or.inl ⟨oneDimRobinEigenvalue_two_of_neg_two, rfl, rfl⟩)
        · have hμ := oneDimRobinEigenvalue_two_of_Ioo hgt hα
          have hspec := posMinusRoot_spec_zero hgt hα
          have hk_pos : 0 < posMinusRoot α 0 := hspec.1.1
          have hsqrt : √(oneDimRobinEigenvalue α 2) = posMinusRoot α 0 := by
            rw [hμ, sqrt_sq (le_of_lt hk_pos)]
          have hsin : sin (posMinusRoot α 0) ≠ 0 :=
            sin_ne_zero_of_mem_Ioo_nat_mul_pi (j := 0) (by simpa using hspec.1)
          exact Or.inl ⟨hμ ▸ sq_pos_of_pos hk_pos, hsqrt ▸ hsin, hsqrt ▸ hspec.2⟩
      · have hμ := oneDimRobinEigenvalue_ge_three_of_alpha_neg hα (by omega : 3 ≤ m)
        have hspec := posMinusRoot_spec_pos hα (by omega : 1 ≤ m - 2)
        have hk_pos : 0 < posMinusRoot α (m - 2) := pos_of_mem_Ioo_nat_mul_pi hspec.1
        have hsqrt : √(oneDimRobinEigenvalue α m) = posMinusRoot α (m - 2) := by
          rw [hμ, sqrt_sq (le_of_lt hk_pos)]
        exact Or.inl ⟨hμ ▸ sq_pos_of_pos hk_pos,
          hsqrt ▸ sin_ne_zero_of_mem_Ioo_nat_mul_pi hspec.1, hsqrt ▸ hspec.2⟩

/-- **Proposition 2.1(c)**: For every $\alpha \in \mathbb{R}$ and $m \ge 1$, the eigenspace
associated with $\mu_m(\alpha)$ is one-dimensional and spanned on $[0, 1]$ by
`oneDimRobinMode α m`. -/
theorem proposition_2_1_c (α : ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ → ℝ) :
    IsOneDimRobinEigenpair α (oneDimRobinEigenvalue α m) u ↔
      ∃ c ≠ 0, ∀ x ∈ Icc (0 : ℝ) 1, u x = c * oneDimRobinMode α m x := by
  have hb := proposition_2_1_b α hm
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hne0 : α ≠ 0 := ne_of_lt hα_neg
    rcases hb.2.2 hα_neg with ⟨hμ_pos, hsin, heq⟩ | ⟨hμ0, rfl, rfl⟩ | ⟨hμ_neg, hbranch⟩
    · have hnotlt : ¬ oneDimRobinEigenvalue α m < 0 := not_lt.mpr (le_of_lt hμ_pos)
      have hnotcrit : ¬ (α = -2 ∧ m = 2) := by
        rintro ⟨rfl, rfl⟩
        rw [oneDimRobinEigenvalue_two_of_neg_two] at hμ_pos
        exact lt_irrefl 0 hμ_pos
      rw [isOneDimRobinEigenpair_iff_of_alpha_neg hα_neg hμ_pos]
      simp [heq, hsin, oneDimRobinMode_apply, hne0, hnotcrit, hnotlt]
    · rw [hμ0, isOneDimRobinEigenpair_iff_of_mu_zero]
      simp [oneDimRobinMode_apply]
    · have hnotcrit : ¬ (α = -2 ∧ m = 2) := by
        rintro ⟨rfl, rfl⟩
        rw [oneDimRobinEigenvalue_two_of_neg_two] at hμ_neg
        exact lt_irrefl 0 hμ_neg
      rw [isOneDimRobinEigenpair_iff_of_mu_neg hμ_neg]
      have hcond :
          (α < 0 ∧ oneDimAlphaPlusNeg (oneDimRobinEigenvalue α m) = α) ∨
            (α < -2 ∧ oneDimAlphaMinusNeg (oneDimRobinEigenvalue α m) = α) := by
        rcases hbranch with h1 | h2
        · exact Or.inl ⟨hα_neg, h1⟩
        · exact Or.inr ⟨h2 ▸ oneDimAlphaMinusNeg_lt_neg_two hμ_neg, h2⟩
      simp [hcond, oneDimRobinMode_apply, hne0, hnotcrit, hμ_neg]
  · by_cases hm1 : m = 1
    · subst hm1
      have hμ0 : oneDimRobinEigenvalue 0 1 = 0 := by simp [oneDimRobinEigenvalue_of_alpha_zero]
      rw [hμ0, isOneDimRobinEigenpair_iff_of_mu_zero]
      simp [oneDimRobinMode_apply, oneDimZeroAlphaMode_apply]
    · have hμ := oneDimRobinEigenvalue_of_alpha_zero hm
      have hpos : 0 < ((m : ℝ) - 1) * π := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        nlinarith [pi_pos]
      have hμ_pos : 0 < oneDimRobinEigenvalue 0 m := hμ ▸ sq_pos_of_pos hpos
      rw [isOneDimRobinEigenpair_iff_of_alpha_zero_pos hμ_pos]
      have hj : ∃ j : ℕ, 1 ≤ j ∧ oneDimRobinEigenvalue 0 m = ((j : ℝ) * π) ^ 2 :=
        ⟨m - 1, by omega, by rw [hμ, Nat.cast_sub hm, Nat.cast_one]⟩
      have hsqrt : √(oneDimRobinEigenvalue 0 m) = ((m : ℝ) - 1) * π := by
        rw [hμ, sqrt_sq (le_of_lt hpos)]
      simp [hj, hsqrt, oneDimRobinMode_apply, oneDimZeroAlphaMode_apply]
  · rcases hb.1 hα_pos with ⟨hμ_pos, hsin, heq⟩
    have hne0 : α ≠ 0 := ne_of_gt hα_pos
    have hnotcrit : ¬ (α = -2 ∧ m = 2) := by rintro ⟨h, _⟩; linarith
    have hnotlt : ¬ oneDimRobinEigenvalue α m < 0 := not_lt.mpr (le_of_lt hμ_pos)
    rw [isOneDimRobinEigenpair_iff_of_alpha_pos hα_pos hμ_pos]
    simp [heq, hsin, oneDimRobinMode_apply, hne0, hnotcrit, hnotlt]

private lemma mem_Ioo_nat_mul_pi_of_pos_of_sin_ne_zero {k : ℝ} (hk : 0 < k) (hsin : sin k ≠ 0) :
    ∃ j : ℕ, k ∈ Ioo ((j : ℝ) * π) (((j : ℝ) + 1) * π) := by
  let j := ⌊k / π⌋₊
  have h1 : (j : ℝ) * π ≤ k := (le_div_iff₀ pi_pos).mp (Nat.floor_le (le_of_lt (div_pos hk pi_pos)))
  have h2 : k < ((j : ℝ) + 1) * π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one (k / π))
  have hne : (j : ℝ) * π ≠ k := fun heq ↦ hsin (by rw [← heq, sin_nat_mul_pi])
  exact ⟨j, lt_of_le_of_ne h1 hne, h2⟩

/-- Complete classification of the eigenvalues of the one-dimensional Robin problem (2.1):
$\mu$ is an eigenvalue if and only if $\mu = \mu_m(\alpha)$ for some $m \ge 1$. -/
theorem isOneDimRobinEigenvalue_iff_exists_eq (α μ : ℝ) :
    IsOneDimRobinEigenvalue α μ ↔ ∃ m : ℕ, 1 ≤ m ∧ μ = oneDimRobinEigenvalue α m := by
  rw [isOneDimRobinEigenvalue_iff]
  constructor
  · rintro ⟨u, hu⟩
    rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
    · rcases ((isOneDimRobinEigenpair_iff_of_mu_neg hμ_neg α u).mp hu).1 with
        ⟨hα_neg, hplus⟩ | ⟨hα_lt, hminus⟩
      · exact ⟨1, le_rfl, (oneDimRobinEigenvalue_one_of_alpha_neg hα_neg).symm ▸
          negPlusRoot_unique hα_neg hμ_neg hplus⟩
      · exact ⟨2, by omega, (oneDimRobinEigenvalue_two_of_lt_neg_two hα_lt).symm ▸
          negMinusRoot_unique hα_lt hμ_neg hminus⟩
    · rcases (isOneDimRobinEigenpair_iff_of_mu_zero α u).mp hu with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨1, le_rfl, by simp [oneDimRobinEigenvalue_of_alpha_zero le_rfl]⟩
      · exact ⟨2, by omega, by rw [oneDimRobinEigenvalue_two_of_neg_two]⟩
    · have hk : 0 < √μ := sqrt_pos.mpr hμ_pos
      have hk2 : √μ ^ 2 = μ := sq_sqrt (le_of_lt hμ_pos)
      rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
      · have hc := (isOneDimRobinEigenpair_iff_of_alpha_neg hα_neg hμ_pos u).mp hu
        rcases mem_Ioo_nat_mul_pi_of_pos_of_sin_ne_zero hk hc.2.1 with ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0
          have hj' : √μ ∈ Ioo (0 : ℝ) π := by simpa using hj
          have hα1 : -2 < α := hc.1 ▸ neg_two_lt_oneDimAlphaMinusPos_of_mem_Ioo hj'
          refine ⟨2, by omega, ?_⟩
          rw [oneDimRobinEigenvalue_two_of_Ioo hα1 hα_neg,
            ← posMinusRoot_unique_zero hα1 hα_neg hj' hc.1, hk2]
        · refine ⟨j + 2, by omega, ?_⟩
          rw [oneDimRobinEigenvalue_ge_three_of_alpha_neg hα_neg (by omega), Nat.add_sub_cancel,
            ← posMinusRoot_unique_pos hα_neg (Nat.pos_of_ne_zero hj0) hj hc.1, hk2]
      · rcases ((isOneDimRobinEigenpair_iff_of_alpha_zero_pos hμ_pos u).mp hu).1 with ⟨j, _, rfl⟩
        refine ⟨j + 1, by omega, ?_⟩
        rw [oneDimRobinEigenvalue_of_alpha_zero (by omega)]; push_cast; ring
      · have hc := (isOneDimRobinEigenpair_iff_of_alpha_pos hα_pos hμ_pos u).mp hu
        rcases mem_Ioo_nat_mul_pi_of_pos_of_sin_ne_zero hk hc.2.1 with ⟨j, hj⟩
        refine ⟨j + 1, by omega, ?_⟩
        rw [oneDimRobinEigenvalue_of_alpha_pos hα_pos (by omega), Nat.add_sub_cancel,
          ← posPlusRoot_unique hα_pos hj hc.1, hk2]
  · rintro ⟨m, hm, rfl⟩
    exact ⟨oneDimRobinMode α m,
      (proposition_2_1_c α hm _).mpr ⟨1, one_ne_zero, fun _ _ ↦ (one_mul _).symm⟩⟩

/-- Uniqueness of the strictly increasing enumeration of the one-dimensional Robin spectrum on
$\{m \in \mathbb{N} \mid m \ge 1\}$. -/
theorem eq_oneDimRobinEigenvalue_of_strictMonoOn {α : ℝ} {seq : ℕ → ℝ}
    (hmono : StrictMonoOn seq (Ici 1))
    (hspec : ∀ μ, IsOneDimRobinEigenvalue α μ ↔ ∃ m, 1 ≤ m ∧ μ = seq m) :
    ∀ m, 1 ≤ m → seq m = oneDimRobinEigenvalue α m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases (isOneDimRobinEigenvalue_iff_exists_eq α (seq m)).mp
      ((hspec (seq m)).mpr ⟨m, hm, rfl⟩) with ⟨k, hk1, hkm⟩
    have hmk : m ≤ k := by
      by_contra hlt; push Not at hlt
      linarith [ih k hlt hk1, hmono hk1 hm hlt]
    have hle1 : oneDimRobinEigenvalue α m ≤ seq m :=
      hkm ▸ (oneDimRobinEigenvalue_strictMonoOn α).monotoneOn hm hk1 hmk
    rcases (hspec _).mp ((isOneDimRobinEigenvalue_iff_exists_eq α _).mpr ⟨m, hm, rfl⟩) with
      ⟨j, hj1, hjm⟩
    have hmj : m ≤ j := by
      by_contra hlt; push Not at hlt
      linarith [ih j hlt hj1, oneDimRobinEigenvalue_strictMonoOn α hj1 hm hlt]
    have hle2 : seq m ≤ oneDimRobinEigenvalue α m :=
      hjm ▸ hmono.monotoneOn hm hj1 hmj
    exact le_antisymm hle2 hle1

/-! ## Section 4: Post-Proof Remarks and Errata -/

/-- For $\alpha \ge 0$, the one-dimensional Robin problem has no negative eigenvalues. -/
theorem card_neg_oneDimRobinEigenvalues_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    Nat.card {μ : ℝ | IsOneDimRobinEigenvalue α μ ∧ μ < 0} = 0 := by
  have hempty : {μ : ℝ | IsOneDimRobinEigenvalue α μ ∧ μ < 0} = ∅ := by
    ext μ
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hμ
    rcases (isOneDimRobinEigenvalue_iff_exists_eq α μ).mp hμ with ⟨m, hm, rfl⟩
    have h1 : oneDimRobinEigenvalue α 1 ≤ oneDimRobinEigenvalue α m :=
      (oneDimRobinEigenvalue_strictMonoOn α).monotoneOn (by simp : (1 : ℕ) ∈ Ici 1) hm hm
    rcases lt_or_eq_of_le hα with hpos | rfl
    · linarith [(proposition_2_1_a α).1 hpos]
    · linarith [(proposition_2_1_a 0).2.1 rfl]
  rw [hempty]; simp

/-- For $\alpha \in [-2, 0)$, the one-dimensional Robin problem has exactly one negative
eigenvalue, namely $\mu_1(\alpha)$. -/
theorem card_neg_oneDimRobinEigenvalues_of_Ico {α : ℝ} (hα1 : -2 ≤ α) (hα2 : α < 0) :
    Nat.card {μ : ℝ | IsOneDimRobinEigenvalue α μ ∧ μ < 0} = 1 := by
  have hset : {μ : ℝ | IsOneDimRobinEigenvalue α μ ∧ μ < 0} =
      {oneDimRobinEigenvalue α 1} := by
    ext μ
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hμ, hneg⟩
      rcases (isOneDimRobinEigenvalue_iff_exists_eq α μ).mp hμ with ⟨m, hm, rfl⟩
      by_cases hm1 : m = 1
      · rw [hm1]
      · have h2le : oneDimRobinEigenvalue α 2 ≤ oneDimRobinEigenvalue α m :=
          (oneDimRobinEigenvalue_strictMonoOn α).monotoneOn
            (by norm_num : (2 : ℕ) ∈ Ici 1) hm (by omega)
        have h2nonneg : 0 ≤ oneDimRobinEigenvalue α 2 := by
          rcases lt_or_eq_of_le hα1 with hgt | rfl
          · exact le_of_lt ((proposition_2_1_a α).2.2.1 hgt hα2).2
          · exact le_of_eq ((proposition_2_1_a (-2)).2.2.2.1 rfl).2.symm
        linarith
    · rintro rfl
      refine ⟨(isOneDimRobinEigenvalue_iff_exists_eq α _).mpr ⟨1, le_rfl, rfl⟩, ?_⟩
      rw [oneDimRobinEigenvalue_one_of_alpha_neg hα2]
      exact (negPlusRoot_spec hα2).1
  rw [hset]; simp

/-- For $\alpha < -2$, the one-dimensional Robin problem has exactly two negative eigenvalues,
namely $\mu_1(\alpha) < \mu_2(\alpha) < 0$. -/
theorem card_neg_oneDimRobinEigenvalues_of_lt_neg_two {α : ℝ} (hα : α < -2) :
    Nat.card {μ : ℝ | IsOneDimRobinEigenvalue α μ ∧ μ < 0} = 2 := by
  have hset : {μ : ℝ | IsOneDimRobinEigenvalue α μ ∧ μ < 0} =
      {oneDimRobinEigenvalue α 1, oneDimRobinEigenvalue α 2} := by
    ext μ
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hμ, hneg⟩
      rcases (isOneDimRobinEigenvalue_iff_exists_eq α μ).mp hμ with ⟨m, hm, rfl⟩
      by_cases hm1 : m = 1
      · exact Or.inl (by rw [hm1])
      · by_cases hm2 : m = 2
        · exact Or.inr (by rw [hm2])
        · have h3le : oneDimRobinEigenvalue α 3 ≤ oneDimRobinEigenvalue α m :=
            (oneDimRobinEigenvalue_strictMonoOn α).monotoneOn
              (by norm_num : (3 : ℕ) ∈ Ici 1) hm (by omega)
          linarith [((proposition_2_1_a α).2.2.2.2.1 hα).2]
    · rintro (rfl | rfl)
      · refine ⟨(isOneDimRobinEigenvalue_iff_exists_eq α _).mpr ⟨1, le_rfl, rfl⟩, ?_⟩
        rw [oneDimRobinEigenvalue_one_of_alpha_neg (by linarith)]
        exact (negPlusRoot_spec (by linarith)).1
      · exact ⟨(isOneDimRobinEigenvalue_iff_exists_eq α _).mpr ⟨2, by omega, rfl⟩,
          ((proposition_2_1_a α).2.2.2.2.1 hα).1⟩
  have hne : oneDimRobinEigenvalue α 1 ≠ oneDimRobinEigenvalue α 2 :=
    ne_of_lt (oneDimRobinEigenvalue_strictMonoOn α (by norm_num : (1 : ℕ) ∈ Ici 1)
      (by norm_num : (2 : ℕ) ∈ Ici 1) (by omega))
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- As $\alpha \to -\infty$, the first eigenvalue $\mu_1(\alpha) \to -\infty$. -/
theorem tendsto_oneDimRobinEigenvalue_one_alpha_atBot :
    Tendsto (fun α : ℝ ↦ oneDimRobinEigenvalue α 1) atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro M
  set μ₀ := min M (-1)
  have hμ₀ : μ₀ < 0 := lt_of_le_of_lt (min_le_right M (-1)) (by norm_num)
  refine ⟨oneDimAlphaPlusNeg μ₀, fun α hα ↦ ?_⟩
  have hα_neg : α < 0 := lt_of_le_of_lt hα (oneDimAlphaPlusNeg_neg hμ₀)
  rw [oneDimRobinEigenvalue_one_of_alpha_neg hα_neg]
  have hspec := negPlusRoot_spec hα_neg
  have hle : negPlusRoot α ≤ μ₀ := by
    by_contra hgt; push Not at hgt
    linarith [strictMonoOn_oneDimAlphaPlusNeg (le_of_lt hμ₀) (le_of_lt hspec.1) hgt, hspec.2]
  exact le_trans hle (min_le_left M (-1))

/-- As $\alpha \to -\infty$, the second eigenvalue $\mu_2(\alpha) \to -\infty$. -/
theorem tendsto_oneDimRobinEigenvalue_two_alpha_atBot :
    Tendsto (fun α : ℝ ↦ oneDimRobinEigenvalue α 2) atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro M
  set μ₀ := min M (-1)
  have hμ₀ : μ₀ < 0 := lt_of_le_of_lt (min_le_right M (-1)) (by norm_num)
  refine ⟨oneDimAlphaMinusNeg μ₀, fun α hα ↦ ?_⟩
  have hα_lt : α < -2 := lt_of_le_of_lt hα (oneDimAlphaMinusNeg_lt_neg_two hμ₀)
  rw [oneDimRobinEigenvalue_two_of_lt_neg_two hα_lt]
  have hspec := negMinusRoot_spec hα_lt
  have hle : negMinusRoot α ≤ μ₀ := by
    by_contra hgt; push Not at hgt
    linarith [strictMonoOn_oneDimAlphaMinusNeg hμ₀ hspec.1 hgt, hspec.2]
  exact le_trans hle (min_le_left M (-1))

/-- **Erratum 1 (disproof of the positivity phrasing in the preamble of Proposition 2.1)**:
for every $\alpha \le 0$, the first eigenvalue $\mu_1(\alpha)$ is not positive. -/
theorem not_oneDimRobinEigenvalue_one_pos_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    ¬ 0 < oneDimRobinEigenvalue α 1 := by
  rcases lt_or_eq_of_le hα with hneg | rfl
  · rw [oneDimRobinEigenvalue_one_of_alpha_neg hneg]
    exact not_lt.mpr (le_of_lt (negPlusRoot_spec hneg).1)
  · rw [(proposition_2_1_a 0).2.1 rfl]; exact lt_irrefl 0

/-- **Erratum 2a (disproof of $\mu_2 \in (\pi, 2\pi)$ for $\alpha > 0$)**:
for every $\alpha > 0$, $\mu_2(\alpha) > \pi^2 > 2\pi$, so $\mu_2(\alpha) \notin (\pi, 2\pi)$. -/
theorem not_oneDimRobinEigenvalue_two_mem_Ioo_pi_two_pi {α : ℝ} (hα : 0 < α) :
    oneDimRobinEigenvalue α 2 ∉ Ioo π (2 * π) := by
  intro hmem
  have hb := (oneDimRobinEigenvalue_bounds_of_alpha_pos hα (by omega : 1 ≤ 2)).1
  norm_num at hb
  have hpi : 3 < π := pi_gt_three
  nlinarith [hmem.2]

/-- **Erratum 2b (disproof of $\mu_1 \in (0, \pi)$ for all $\alpha > 0$)**:
there exists $\alpha > 0$ such that $\mu_1(\alpha) > \pi$, and in particular
$\mu_1(\alpha) \notin (0, \pi)$. -/
theorem exists_alpha_pos_oneDimRobinEigenvalue_one_gt_pi :
    ∃ α > 0, π < oneDimRobinEigenvalue α 1 ∧ oneDimRobinEigenvalue α 1 ∉ Ioo 0 π := by
  have h2_mem : (2 : ℝ) ∈ Ioo (((0 : ℕ) : ℝ) * π) ((((0 : ℕ) : ℝ) + 1) * π) := by
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul, mem_Ioo]
    exact ⟨by norm_num, by linarith [pi_gt_three]⟩
  have hα_pos : 0 < oneDimAlphaPlusPos 2 :=
    oneDimAlphaPlusPos_pos (by norm_num) (sin_ne_zero_of_mem_Ioo_nat_mul_pi h2_mem)
  have hμ1 : oneDimRobinEigenvalue (oneDimAlphaPlusPos 2) 1 = 4 := by
    rw [oneDimRobinEigenvalue_of_alpha_pos hα_pos le_rfl]
    norm_num [(posPlusRoot_unique hα_pos h2_mem rfl).symm]
  refine ⟨oneDimAlphaPlusPos 2, hα_pos, hμ1 ▸ pi_lt_four, ?_⟩
  rw [hμ1]; intro hmem; linarith [hmem.2, pi_lt_four]

/-- **Erratum 2 sharp repair**: for every $\alpha > 0$, the square roots satisfy
$\sqrt{\mu_1(\alpha)} \in (0, \pi)$ and $\sqrt{\mu_2(\alpha)} \in (\pi, 2\pi)$, while the
eigenvalues themselves satisfy $\mu_1(\alpha) \in (0, \pi^2)$ and
$\mu_2(\alpha) \in (\pi^2, 4\pi^2)$. -/
theorem oneDimRobinEigenvalue_one_two_mem_Ioo_of_pos {α : ℝ} (hα : 0 < α) :
    √(oneDimRobinEigenvalue α 1) ∈ Ioo 0 π ∧
      √(oneDimRobinEigenvalue α 2) ∈ Ioo π (2 * π) ∧
      oneDimRobinEigenvalue α 1 ∈ Ioo 0 (π ^ 2) ∧
      oneDimRobinEigenvalue α 2 ∈ Ioo (π ^ 2) (4 * π ^ 2) := by
  have h1 := posPlusRoot_spec hα 0
  have h2 := posPlusRoot_spec hα 1
  have hsq1 : √(oneDimRobinEigenvalue α 1) = posPlusRoot α 0 := by
    rw [oneDimRobinEigenvalue_of_alpha_pos hα le_rfl]
    simpa using sqrt_sq (le_of_lt (pos_of_mem_Ioo_nat_mul_pi h1.1))
  have hsq2 : √(oneDimRobinEigenvalue α 2) = posPlusRoot α 1 := by
    rw [oneDimRobinEigenvalue_of_alpha_pos hα (by omega : 1 ≤ 2)]
    simpa using sqrt_sq (le_of_lt (pos_of_mem_Ioo_nat_mul_pi h2.1))
  have hb1 := oneDimRobinEigenvalue_bounds_of_alpha_pos hα le_rfl
  have hb2 := oneDimRobinEigenvalue_bounds_of_alpha_pos hα (by omega : 1 ≤ 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsq1]; simpa using h1.1
  · rw [hsq2]; have h2' := h2.1; norm_num at h2'; exact h2'
  · norm_num at hb1; exact hb1
  · norm_num at hb2; exact hb2

end Papers.arxiv_2510_26331
