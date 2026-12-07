module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2506_21730.InertialDynamicsDefs

import PaperLib.Optimization.FirstOrder.PolyakStepsize
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Polyak–Łojasiewicz Convergence Rates for Inertial Dynamics with Hessian Damping

Continuous-time convergence-rate analysis on an arbitrary real Hilbert space `H` for second-order
inertial differential equations combining asymptotically vanishing viscous damping `(α / t) • ẋ(t)`
and geometric Hessian-driven damping `β • ∇²f(x(t)) ẋ(t)` under the Polyak–Łojasiewicz inequality
(`arXiv:2506.21730v2`, Section 2.1).

## Main declarations

* `Papers.arxiv_2506_21730.avdh_suboptimality_le_exp_of_le`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_rpow_of_gt`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_of_isPolyakLojasiewicz`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_at_turnTime`: two-regime exponential to
  `O(1 / t ^ (2 * α))` convergence and `exp (-2 * α)` reduction at the turning time
  `T = α / (μ * β)` under the Polyak–Łojasiewicz inequality (without requiring convexity).
* `Papers.arxiv_2506_21730.avdh_tendsto_rpow_mul_sub_zero`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_isLittleO_of_isPolyakLojasiewicz`: asymptotic
  `o(1 / t ^ (2 * α))` decay under the Polyak–Łojasiewicz inequality and `L`-smoothness.
* `Papers.arxiv_2506_21730.exists_nontrivial_avdh_pl_witness`: closed-form non-degenerate
  Hilbert-space witness on any nontrivial real Hilbert space `H` under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, Section 2.1):

* Section 2.1, Eq. (2.2) and Theorem 2.2 (`main.tex:184-239`):
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_exp_of_le`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_rpow_of_gt`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_le_of_isPolyakLojasiewicz`,
  `Papers.arxiv_2506_21730.avdh_tendsto_rpow_mul_sub_zero`,
  `Papers.arxiv_2506_21730.avdh_suboptimality_isLittleO_of_isPolyakLojasiewicz`.
* Section 2.1, Remark 2.4 (`main.tex:249-251`):
  `Papers.arxiv_2506_21730.avdh_suboptimality_at_turnTime`.
* Section 2.1, non-degenerate Hilbert-space witness:
  `Papers.arxiv_2506_21730.exists_nontrivial_avdh_pl_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter InnerProductSpace Set
open scoped RealInnerProductSpace Topology

/-! ### Private calculus, inner-product, and Barbălat helpers -/

section CalculusHelpers

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ D, HasDerivAt φ (φ' t) t) (hle : ∀ t ∈ D, φ' t ≤ 0) :
    AntitoneOn φ D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hle t (interior_subset ht))

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ D, HasDerivAt φ (φ' t) t) (hge : ∀ t ∈ D, 0 ≤ φ' t) :
    MonotoneOn φ D := fun _ ha _ hb hab ↦
  neg_le_neg_iff.1 <| antitoneOn_of_hasDerivAt_nonpos hD (φ := fun t ↦ -φ t)
    (φ' := fun t ↦ -φ' t) (fun t ht ↦ (hφ t ht).neg) (fun t ht ↦ neg_nonpos.2 (hge t ht)) ha hb hab

/-- Lyapunov–Barbălat lemma on `[T₀, ∞)`: if `E ≥ 0` satisfies `E'(t) ≤ -c * g(t)` (`c > 0`) and
`g ≥ 0` has bounded derivative `|g'(t)| ≤ M` on `[T₀, ∞)`, then `g(t) → 0` as `t → ∞`. -/
private lemma tendsto_zero_of_deriv_le_neg_mul {T₀ c M : ℝ} {E E' g g' : ℝ → ℝ}
    (hc : 0 < c) (hM : 0 ≤ M) (hE_nonneg : ∀ t ≥ T₀, 0 ≤ E t)
    (hg_nonneg : ∀ t ≥ T₀, 0 ≤ g t) (hE_deriv : ∀ t ≥ T₀, HasDerivAt E (E' t) t)
    (hE_le : ∀ t ≥ T₀, E' t ≤ -c * g t) (hg_deriv : ∀ t ≥ T₀, HasDerivAt g (g' t) t)
    (hg_bound : ∀ t ≥ T₀, |g' t| ≤ M) :
    Tendsto g atTop (𝓝 0) := by
  have hE_anti : AntitoneOn E (Ici T₀) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ici T₀) (fun t ht ↦ hE_deriv t ht)
      (fun t ht ↦ (hE_le t ht).trans (by nlinarith [hg_nonneg t ht]))
  have hψ_mono : MonotoneOn (fun t ↦ g t + (M + 1) * t) (Ici T₀) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici T₀)
      (fun t ht ↦ (hg_deriv t ht).add ((hasDerivAt_id' t).const_mul (M + 1)))
      (fun t ht ↦ by linarith [(abs_le.1 (hg_bound t ht)).1])
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hM1 : 0 < M + 1 := by linarith
  set h : ℝ := δ / (2 * (M + 1))
  have hh : 0 < h := div_pos hδ (by positivity)
  set Δ : ℝ := c * δ * h / 2
  have hΔ : 0 < Δ := by positivity
  have hstep : ∀ n : ℕ, ∃ t ≥ T₀, E t ≤ E T₀ - n * Δ := by
    intro n
    induction n with
    | zero => exact ⟨T₀, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨tₙ, htₙ, hEtₙ⟩ := ih
      obtain ⟨t, ht_ge, hgt⟩ := hnot tₙ
      have htT₀ : T₀ ≤ t := htₙ.trans ht_ge
      have hEt : E t ≤ E tₙ := hE_anti htₙ htT₀ ht_ge
      have hg_Ge : δ ≤ g t := by
        have hd : ε ≤ g t := by simpa [Real.dist_eq, abs_of_nonneg (hg_nonneg t htT₀)] using hgt
        linarith [show δ = ε / 2 from rfl]
      have hg_window : ∀ s ∈ Icc t (t + h), δ / 2 ≤ g s := fun s hs ↦ by
        have hmono := hψ_mono htT₀ (htT₀.trans hs.1) hs.1
        have hm : (M + 1) * (s - t) ≤ (M + 1) * h :=
          mul_le_mul_of_nonneg_left (by linarith [hs.2]) hM1.le
        have hmh : (M + 1) * h = δ / 2 := by
          dsimp only [h]; have hne : M + 1 ≠ 0 := hM1.ne'; field_simp
        linarith
      have hΦ_anti : AntitoneOn (fun s ↦ E s + (c * δ / 2) * s) (Icc t (t + h)) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Icc t (t + h))
          (fun s hs ↦ (hE_deriv s (htT₀.trans hs.1)).add ((hasDerivAt_id' s).const_mul (c * δ / 2)))
          (fun s hs ↦ by
            linarith [hE_le s (htT₀.trans hs.1),
              mul_le_mul_of_nonneg_left (hg_window s hs) hc.le])
      have hdrop := hΦ_anti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
        (by linarith)
      refine ⟨t + h, by linarith, ?_⟩
      push_cast
      have hΔ_eq : (c * δ / 2) * (t + h) - (c * δ / 2) * t = Δ := by dsimp only [Δ]; ring
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (E T₀ / Δ)
  obtain ⟨t, htT₀, hEt⟩ := hstep N
  linarith [(div_lt_iff₀ hΔ).1 hN, hE_nonneg t htT₀]

end CalculusHelpers

section InnerProductHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasDerivAt_comp_gradient [CompleteSpace H] {f : H → ℝ} {x : ℝ → H} {x' : H} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x t)) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s : ℝ ↦ f (x s)) ⟪gradient f (x t), x'⟫_ℝ t := by
  simpa [Function.comp_def, toDual_apply_apply] using
    (hf.hasGradientAt.hasFDerivAt).comp_hasDerivAt t hx

private lemma norm_grad_sq_le_two_mul_sub_of_hasLipschitzGrad {L fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : TauCeti.HasLipschitzGrad L f g) (hlow : ∀ y : H, fStar ≤ f y) (z : H) :
    ‖g z‖ ^ 2 ≤ 2 * L * (f z - fStar) := by
  rcases hL.nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, zero_mul]
    by_contra! hpos
    set s : ℝ := (f z - fStar + 1) / ‖g z‖ ^ 2
    have hdesc := hL.apply_le_add_inner_add_div_norm_sq z (z - s • g z)
    rw [← hL0, zero_div, zero_mul, add_zero, sub_sub_cancel_left, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq] at hdesc
    have hcancel : s * ‖g z‖ ^ 2 = f z - fStar + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith [hlow (z - s • g z)]
  · exact TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hLpos
      (hL.apply_le_add_inner_add_div_norm_sq z) hlow

private lemma abs_inner_le_div_mul_norm_add_sq {β : ℝ} (hβ : 0 < β) (g v : H) :
    |⟪g, v⟫_ℝ| ≤ (1 / β) * ((1 / 2 : ℝ) * ‖v + β • g‖ ^ 2 + (3 / 2 : ℝ) * β ^ 2 * ‖g‖ ^ 2) := by
  set u : H := v + β • g
  set w : H := β • g
  have hdecomp : β * ⟪g, v⟫_ℝ = ⟪w, u⟫_ℝ - ‖w‖ ^ 2 := by
    have hv_eq : v = u - w := by dsimp only [u, w]; abel
    rw [hv_eq, inner_sub_right]
    dsimp only [w]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg hβ.le, mul_pow]
    ring
  have hcs : |⟪w, u⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
    nlinarith [abs_real_inner_le_norm w u, sq_nonneg (‖u‖ - ‖w‖)]
  have hmul_abs : β * |⟪g, v⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (3 / 2 : ℝ) * β ^ 2 * ‖g‖ ^ 2 := by
    have habs : β * |⟪g, v⟫_ℝ| = |β * ⟪g, v⟫_ℝ| := by rw [abs_mul, abs_of_pos hβ]
    have htri : |⟪w, u⟫_ℝ - ‖w‖ ^ 2| ≤ |⟪w, u⟫_ℝ| + ‖w‖ ^ 2 := by
      simpa using (abs_sub ⟪w, u⟫_ℝ (‖w‖ ^ 2)).trans (by simp)
    have hnorm_w : ‖w‖ ^ 2 = β ^ 2 * ‖g‖ ^ 2 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_pow]
    rw [habs, hdecomp]
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul_abs (one_div_nonneg.2 hβ.le)
  have hlhs : 1 / β * (β * |⟪g, v⟫_ℝ|) = |⟪g, v⟫_ℝ| := by
    have hne : β ≠ 0 := hβ.ne'; field_simp
  rwa [hlhs] at hdiv

end InnerProductHelpers

/-! ### Section 2.1: Convergence rates under the Polyak–Łojasiewicz inequality -/

section PolyakLojasiewicz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_avdhEnergy_omega_zero {α β γ r fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) (hr : r = α * β) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (avdhEnergy β 0 γ fStar f x)
      (-(α / t) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 - β * γ * ‖gradient f (x t)‖ ^ 2) t := by
  refine (hasDerivAt_avdhEnergy (ω := 0) (η := 0) (θ := γ) (fStar := fStar)
    hf hgrad hx (by norm_num) (by simpa using hr) (by ring) ht).congr_deriv ?_
  have ht_ne : t ≠ 0 := ht.ne'
  field_simp; ring

private lemma tendsto_avdhEnergy_omega_zero_nhdsGT {α β γ r fStar : ℝ} {f : H → ℝ}
    {x₀ v₀ : H} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hv₀ : v₀ = -β • gradient f x₀) (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x) :
    Tendsto (avdhEnergy β 0 γ fStar f x) (𝓝[>] 0) (𝓝 (γ * (f x₀ - fStar))) := by
  have hx_lim : Tendsto x (𝓝[>] 0) (𝓝 x₀) :=
    hx.apply_zero ▸ hx.continuousWithinAt_zero.mono Ioi_subset_Ici_self
  have hf_lim : Tendsto (fun t : ℝ ↦ f (x t)) (𝓝[>] 0) (𝓝 (f x₀)) :=
    (hf.continuous.tendsto x₀).comp hx_lim
  have hg_lim : Tendsto (fun t : ℝ ↦ gradient f (x t)) (𝓝[>] 0) (𝓝 (gradient f x₀)) :=
    (hgrad.continuous.tendsto x₀).comp hx_lim
  have hu_lim : Tendsto (fun t : ℝ ↦ deriv x t + β • gradient f (x t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [hv₀] using hx.tendsto_deriv_zero.add (hg_lim.const_smul β)
  have hterm1 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_norm.tendsto (0 : H)).comp hu_lim).pow 2).const_mul (1 / 2 : ℝ)
  have hterm3 : Tendsto (fun t : ℝ ↦ γ * (f (x t) - fStar)) (𝓝[>] 0) (𝓝 (γ * (f x₀ - fStar))) :=
    (hf_lim.sub_const fStar).const_mul γ
  have heq : avdhEnergy β 0 γ fStar f x =
      fun t : ℝ ↦ (1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 + γ * (f (x t) - fStar) :=
    funext fun _ ↦ by simp
  rw [heq]
  simpa using hterm1.add hterm3

private lemma avdhEnergy_le_exp_of_le_turn {α β γ r μ fStar : ℝ} {f : H → ℝ}
    {x₀ v₀ : H} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hv₀ : v₀ = -β • gradient f x₀) (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x)
    {t : ℝ} (ht : 0 < t) (ht_le : t ≤ α / (μ * β)) :
    avdhEnergy β 0 γ fStar f x t ≤ γ * (f x₀ - fStar) * Real.exp (-2 * μ * β * t) := by
  have hμβ : 0 < μ * β := mul_pos hpl.pos hβ
  set T : ℝ := α / (μ * β)
  set ε : ℝ → ℝ := avdhEnergy β 0 γ fStar f x
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * β * s) * ε s
  have hΦ_deriv : ∀ s ∈ Ioc 0 T, HasDerivAt Φ
      (Real.exp (2 * μ * β * s) * (2 * μ * β * ε s +
        (-(α / s) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 -
          β * γ * ‖gradient f (x s)‖ ^ 2))) s := fun s hs ↦ by
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (2 * μ * β * τ))
        (Real.exp (2 * μ * β * s) * (2 * μ * β)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (2 * μ * β)).exp
    have hεs := hasDerivAt_avdhEnergy_omega_zero (fStar := fStar) hf hgrad hx.trajectory hr hs.1
    exact (hexp.fun_mul hεs).congr_deriv (by ring)
  have hΦ_anti : AntitoneOn Φ (Ioc 0 T) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ioc 0 T) hΦ_deriv fun s hs ↦ by
      have hαs : μ * β ≤ α / s := by rw [le_div_iff₀ hs.1]; linarith [(le_div_iff₀ hμβ).1 hs.2]
      have hg_le : 2 * μ * β * γ * (f (x s) - fStar) ≤ β * γ * ‖gradient f (x s)‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (x s))
          (mul_nonneg hβ.le hγ.le)]
      have hk_le : 2 * μ * β * ((1 / 2 : ℝ) * ‖deriv x s + β • gradient f (x s)‖ ^ 2) ≤
          (α / s) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right hαs (sq_nonneg ‖deriv x s + β • gradient f (x s)‖)]
      have hε_eq : ε s = (1 / 2 : ℝ) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 +
          γ * (f (x s) - fStar) := by simp [ε]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by rw [hε_eq]; linarith)
  have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, Φ t ≤ Φ s := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hΦ_anti ⟨hs.1, hs.2.le.trans ht_le⟩ ⟨ht, ht_le⟩ hs.2.le
  have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (2 * μ * β * s)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ ↦ Real.exp (2 * μ * β * s) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hΦ_lim : Tendsto Φ (𝓝[>] 0) (𝓝 (γ * (f x₀ - fStar))) := by
    simpa only [one_mul] using
      hexp0.mul (tendsto_avdhEnergy_omega_zero_nhdsGT (fStar := fStar) hf hgrad hv₀ hx)
  have hmul := mul_le_mul_of_nonneg_right (ge_of_tendsto hΦ_lim hev)
    (Real.exp_pos (-2 * μ * β * t)).le
  have hexp_cancel : Real.exp (2 * μ * β * t) * ε t * Real.exp (-2 * μ * β * t) = ε t := by
    rw [show Real.exp (2 * μ * β * t) * ε t * Real.exp (-2 * μ * β * t) =
      (Real.exp (2 * μ * β * t) * Real.exp (-2 * μ * β * t)) * ε t by ring, ← Real.exp_add]
    simp
  rwa [hexp_cancel] at hmul

/-- **Linear (exponential) convergence regime for `(AVD-H)` under Polyak–Łojasiewicz
(`0 < t ≤ α / (μ * β)`).** With `r = α * β` and initial velocity `v₀ = -β • ∇f(x₀)`,
`f (x t) - fStar ≤ (f x₀ - fStar) * Real.exp (-2 * μ * β * t)` independently of `γ > 0`. -/
theorem avdh_suboptimality_le_exp_of_le {α β γ r μ fStar : ℝ} {f : H → ℝ}
    {x₀ v₀ : H} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hv₀ : v₀ = -β • gradient f x₀) (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x)
    {t : ℝ} (ht : 0 < t) (ht_le : t ≤ α / (μ * β)) :
    f (x t) - fStar ≤ (f x₀ - fStar) * Real.exp (-2 * μ * β * t) := by
  have hε := avdhEnergy_le_exp_of_le_turn hf hgrad hpl hβ hγ hr hv₀ hx ht ht_le
  have hdiv := (sub_le_avdhEnergy_div (β := β) (ω := 0) (θ := γ) (fStar := fStar)
    (f := f) (x := x) hγ le_rfl t).trans (div_le_div_of_nonneg_right hε hγ.le)
  have hrhs : γ * (f x₀ - fStar) * Real.exp (-2 * μ * β * t) / γ =
      (f x₀ - fStar) * Real.exp (-2 * μ * β * t) := by
    have hγ_ne : γ ≠ 0 := hγ.ne'; field_simp
  rwa [hrhs] at hdiv

/-- **Suboptimality reduction by `exp (-2 * α)` at the turning time `T = α / (μ * β)`.**
At the transition time `t = α / (μ * β)` between the exponential and polynomial regimes, the
optimality gap satisfies `f (x (α / (μ * β))) - fStar ≤ (f x₀ - fStar) * Real.exp (-2 * α)`.
In particular, larger `μ` yields an earlier turning time `α / (μ * β)`. -/
theorem avdh_suboptimality_at_turnTime {α β γ r μ fStar : ℝ} {f : H → ℝ}
    {x₀ v₀ : H} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hv₀ : v₀ = -β • gradient f x₀) (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x) :
    f (x (α / (μ * β))) - fStar ≤ (f x₀ - fStar) * Real.exp (-2 * α) := by
  have hT : 0 < α / (μ * β) := div_pos hα (mul_pos hpl.pos hβ)
  have hbound := avdh_suboptimality_le_exp_of_le hf hgrad hpl hβ hγ hr hv₀ hx hT le_rfl
  have hexp : -2 * μ * β * (α / (μ * β)) = -2 * α := by
    have hμ_ne : μ ≠ 0 := hpl.pos.ne'; have hβ_ne : β ≠ 0 := hβ.ne'; field_simp
  rwa [hexp] at hbound

/-- **Fast polynomial `O(1 / t ^ (2 * α))` regime for `(AVD-H)` under Polyak–Łojasiewicz
(`α / (μ * β) < t`).** After the turning time `T = α / (μ * β)`,
`f (x t) - fStar ≤ (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) * (1 / t ^ (2 * α))`. -/
theorem avdh_suboptimality_le_rpow_of_gt {α β γ r μ fStar : ℝ} {f : H → ℝ}
    {x₀ v₀ : H} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hv₀ : v₀ = -β • gradient f x₀) (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x)
    {t : ℝ} (ht_gt : α / (μ * β) < t) :
    f (x t) - fStar ≤
      (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) * (1 / t ^ (2 * α)) := by
  have hμβ : 0 < μ * β := mul_pos hpl.pos hβ
  set T : ℝ := α / (μ * β)
  have hT_pos : 0 < T := div_pos hα hμβ
  have ht_pos : 0 < t := hT_pos.trans ht_gt
  set ε : ℝ → ℝ := avdhEnergy β 0 γ fStar f x
  have hεT : ε T ≤ γ * (f x₀ - fStar) * Real.exp (-2 * α) := by
    have h1 := avdhEnergy_le_exp_of_le_turn hf hgrad hpl hβ hγ hr hv₀ hx hT_pos le_rfl
    have hexp_eq : -2 * μ * β * T = -2 * α := by
      dsimp only [T]
      have hμ_ne : μ ≠ 0 := hpl.pos.ne'; have hβ_ne : β ≠ 0 := hβ.ne'
      field_simp
    rwa [hexp_eq] at h1
  let Φ : ℝ → ℝ := fun s ↦ s ^ (2 * α) * ε s
  have hΦ_deriv : ∀ s ∈ Ici T, HasDerivAt Φ
      (s ^ (2 * α) *
        ((2 * α / s) * ε s +
          (-(α / s) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 -
            β * γ * ‖gradient f (x s)‖ ^ 2))) s := fun s hs ↦ by
    have hs_pos : 0 < s := hT_pos.trans_le hs
    have hrpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * α)) (2 * α * s ^ (2 * α - 1)) s :=
      (Real.hasStrictDerivAt_rpow_const_of_ne hs_pos.ne' (2 * α)).hasDerivAt
    have hεs := hasDerivAt_avdhEnergy_omega_zero (fStar := fStar) hf hgrad hx.trajectory hr hs_pos
    refine (hrpow.fun_mul hεs).congr_deriv ?_
    rw [Real.rpow_sub_one hs_pos.ne' (2 * α)]; ring
  have hΦ_anti : AntitoneOn Φ (Ici T) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ici T) hΦ_deriv fun s hs ↦ by
      have hs_pos : 0 < s := hT_pos.trans_le hs
      have hαs : α / s ≤ μ * β := by
        rw [div_le_iff₀ hs_pos]; linarith [(div_le_iff₀ hμβ).1 hs]
      have h2αs : 2 * α / s ≤ 2 * (μ * β) := by rw [mul_div_assoc]; linarith
      have hg_le : (2 * α / s) * (γ * (f (x s) - fStar)) ≤ β * γ * ‖gradient f (x s)‖ ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_right h2αs (mul_nonneg hγ.le (hpl.sub_nonneg (x s)))
        have hm2 := mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (x s))
          (mul_nonneg hβ.le hγ.le)
        linarith
      have hε_eq : ε s = (1 / 2 : ℝ) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 +
          γ * (f (x s) - fStar) := by simp [ε]
      have hrew : (2 * α / s) * ((1 / 2 : ℝ) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 +
          γ * (f (x s) - fStar)) =
          (α / s) * ‖deriv x s + β • gradient f (x s)‖ ^ 2 +
            (2 * α / s) * (γ * (f (x s) - fStar)) := by ring
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hs_pos.le _)
        (by rw [hε_eq, hrew]; linarith)
  have hΦ_le : t ^ (2 * α) * ε t ≤ T ^ (2 * α) * ε T := hΦ_anti (le_refl T) ht_gt.le ht_gt.le
  have hconst_eq : T ^ (2 * α) * Real.exp (-2 * α) = (α / (μ * β * Real.exp 1)) ^ (2 * α) := by
    have hbase : α / (μ * β * Real.exp 1) = T * Real.exp (-1) := by
      dsimp only [T]; rw [Real.exp_neg, ← div_div, div_eq_mul_inv]
    rw [hbase, Real.mul_rpow hT_pos.le (Real.exp_pos (-1)).le]
    congr 1
    rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
    ring_nf
  have hε_bound : ε t ≤
      γ * (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) * (1 / t ^ (2 * α)) := by
    have ht_rpow_pos : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht_pos _
    have hprod : t ^ (2 * α) * ε t ≤
        γ * (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) := by
      calc
        t ^ (2 * α) * ε t ≤ T ^ (2 * α) * ε T := hΦ_le
        _ ≤ T ^ (2 * α) * (γ * (f x₀ - fStar) * Real.exp (-2 * α)) :=
          mul_le_mul_of_nonneg_left hεT (Real.rpow_nonneg hT_pos.le _)
        _ = γ * (f x₀ - fStar) * (T ^ (2 * α) * Real.exp (-2 * α)) := by ring
        _ = γ * (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) := by rw [hconst_eq]
    have hdiv := (le_div_iff₀' ht_rpow_pos).2 hprod
    rwa [div_eq_mul_one_div] at hdiv
  have hsub := (sub_le_avdhEnergy_div (β := β) (ω := 0) (θ := γ) (fStar := fStar)
    (f := f) (x := x) hγ le_rfl t).trans (div_le_div_of_nonneg_right hε_bound hγ.le)
  have hrhs : γ * (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) *
      (1 / t ^ (2 * α)) / γ =
      (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) * (1 / t ^ (2 * α)) := by
    have hγ_ne : γ ≠ 0 := hγ.ne'; field_simp
  rwa [hrhs] at hsub

/-- **Two-regime convergence bound for `(AVD-H)` under the Polyak–Łojasiewicz inequality.**
Along any initial-value solution with `r = α * β` and `v₀ = -β • ∇f(x₀)`, the optimality gap
`f (x t) - fStar` decays exponentially for `0 < t ≤ α / (μ * β)` and as `O(1 / t ^ (2 * α))` for
`t > α / (μ * β)`. -/
theorem avdh_suboptimality_le_of_isPolyakLojasiewicz {α β γ r μ fStar : ℝ} {f : H → ℝ}
    {x₀ v₀ : H} {x : ℝ → H}
    (hf : Differentiable ℝ f) (hgrad : Differentiable ℝ (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hv₀ : v₀ = -β • gradient f x₀) (hx : IsAVDHIVPSolution α β γ r f x₀ v₀ x)
    {t : ℝ} (ht : 0 < t) :
    f (x t) - fStar ≤
      if t ≤ α / (μ * β) then
        (f x₀ - fStar) * Real.exp (-2 * μ * β * t)
      else
        (f x₀ - fStar) * (α / (μ * β * Real.exp 1)) ^ (2 * α) * (1 / t ^ (2 * α)) := by
  split_ifs with hle
  · exact avdh_suboptimality_le_exp_of_le hf hgrad hpl hβ hγ hr hv₀ hx ht hle
  · exact avdh_suboptimality_le_rpow_of_gt hf hgrad hpl hα hβ hγ hr hv₀ hx (not_le.1 hle)

/-- **Asymptotic limit `lim_{t → ∞} t ^ (2 * α) * (f (x t) - fStar) = 0` under Polyak–Łojasiewicz
and `L`-smoothness.** Holds along every `(AVD-H)` trajectory on `(0, ∞)` with `r = α * β` (for
arbitrary initial data and without requiring convexity of `f`). -/
theorem avdh_tendsto_rpow_mul_sub_zero {α β γ r μ L fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hgrad : Differentiable ℝ (gradient f))
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) :
    Tendsto (fun t : ℝ ↦ t ^ (2 * α) * (f (x t) - fStar)) atTop (𝓝 0) := by
  have hf : Differentiable ℝ f := fun z ↦ (hL.hasFDerivAt z).differentiableAt
  have hμβ : 0 < μ * β := mul_pos hpl.pos hβ
  set T₀ : ℝ := 2 * (α / (μ * β))
  have hT₀_pos : 0 < T₀ := by positivity
  set ε : ℝ → ℝ := avdhEnergy β 0 γ fStar f x
  let E : ℝ → ℝ := fun t ↦ t ^ (2 * α) * ε t
  let E' : ℝ → ℝ := fun t ↦ t ^ (2 * α) * ((2 * α / t) * ε t +
    (-(α / t) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 - β * γ * ‖gradient f (x t)‖ ^ 2))
  let g : ℝ → ℝ := fun t ↦ t ^ (2 * α) * (f (x t) - fStar)
  let g' : ℝ → ℝ := fun t ↦
    2 * α * t ^ (2 * α - 1) * (f (x t) - fStar) + t ^ (2 * α) * ⟪gradient f (x t), deriv x t⟫_ℝ
  have hE_nonneg : ∀ t ≥ T₀, 0 ≤ E t := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hε_nn : 0 ≤ ε t := by
      dsimp only [ε]; rw [avdhEnergy_def]
      have h1 : 0 ≤ (1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 := by positivity
      linarith [mul_nonneg hγ.le (hpl.sub_nonneg (x t))]
    exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) hε_nn
  have hg_nonneg : ∀ t ≥ T₀, 0 ≤ g t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (hT₀_pos.trans_le ht).le _) (hpl.sub_nonneg (x t))
  have hE_deriv : ∀ t ≥ T₀, HasDerivAt E (E' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hrpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * α)) (2 * α * t ^ (2 * α - 1)) t :=
      (Real.hasStrictDerivAt_rpow_const_of_ne ht_pos.ne' (2 * α)).hasDerivAt
    have hεt := hasDerivAt_avdhEnergy_omega_zero (fStar := fStar) hf hgrad hx hr ht_pos
    refine (hrpow.fun_mul hεt).congr_deriv ?_
    dsimp only [E']; rw [Real.rpow_sub_one ht_pos.ne' (2 * α)]; ring
  have hE_le : ∀ t ≥ T₀, E' t ≤ -(μ * β * γ) * g t := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have h2α_le : 2 * α / t ≤ μ * β := by
      rw [div_le_iff₀ ht_pos]
      have hT₀_eq : T₀ * (μ * β) = 2 * α := by
        dsimp only [T₀]
        have hμ_ne : μ ≠ 0 := hpl.pos.ne'; have hβ_ne : β ≠ 0 := hβ.ne'
        field_simp
      nlinarith
    have hg_le : 2 * μ * β * γ * (f (x t) - fStar) ≤ β * γ * ‖gradient f (x t)‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left (hpl.two_mul_sub_le_norm_sq (x t))
        (mul_nonneg hβ.le hγ.le)]
    have hterm_le : (2 * α / t) * (γ * (f (x t) - fStar)) ≤ μ * β * γ * (f (x t) - fStar) := by
      linarith [mul_le_mul_of_nonneg_right h2α_le (mul_nonneg hγ.le (hpl.sub_nonneg (x t)))]
    have hε_eq : ε t = (1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 +
        γ * (f (x t) - fStar) := by simp [ε]
    have hrew : (2 * α / t) * ((1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 +
        γ * (f (x t) - fStar)) =
        (α / t) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 +
          (2 * α / t) * (γ * (f (x t) - fStar)) := by ring
    have hinner_le : (2 * α / t) * ε t +
        (-(α / t) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 - β * γ * ‖gradient f (x t)‖ ^ 2) ≤
        -(μ * β * γ * (f (x t) - fStar)) := by rw [hε_eq, hrew]; linarith
    have hmul := mul_le_mul_of_nonneg_left hinner_le (Real.rpow_nonneg ht_pos.le (2 * α))
    dsimp only [E', g]; linarith
  have hE_anti : AntitoneOn E (Ici T₀) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ici T₀) hE_deriv fun t ht ↦
      (hE_le t ht).trans (by nlinarith [hg_nonneg t ht, mul_pos hμβ hγ])
  have hg_deriv : ∀ t ≥ T₀, HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hrpow : HasDerivAt (fun τ : ℝ ↦ τ ^ (2 * α)) (2 * α * t ^ (2 * α - 1)) t :=
      (Real.hasStrictDerivAt_rpow_const_of_ne ht_pos.ne' (2 * α)).hasDerivAt
    have hft : HasDerivAt (fun τ : ℝ ↦ f (x τ) - fStar) ⟪gradient f (x t), deriv x t⟫_ℝ t :=
      (hasDerivAt_comp_gradient (hf (x t)) (hx.differentiableAt ht_pos).hasDerivAt).sub_const fStar
    exact hrpow.fun_mul hft
  set CE : ℝ := E T₀
  have hCE_nn : 0 ≤ CE := hE_nonneg T₀ le_rfl
  set M : ℝ := (2 * α / T₀) * (CE / γ) + (1 / β) * (CE + 3 * β ^ 2 * L * (CE / γ))
  have hM_nn : 0 ≤ M := by have hL_nn := hL.nonneg; dsimp only [M]; positivity
  have hg_bound : ∀ t ≥ T₀, |g' t| ≤ M := fun t ht ↦ by
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hEt : E t ≤ CE := hE_anti (le_refl T₀) ht ht
    have hg_le_CE : g t ≤ CE / γ := by
      have hsub := sub_le_avdhEnergy_div (β := β) (ω := 0) (θ := γ) (fStar := fStar)
        (f := f) (x := x) hγ le_rfl t
      calc
        g t ≤ t ^ (2 * α) * (ε t / γ) :=
          mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg ht_pos.le (2 * α))
        _ = E t / γ := by dsimp only [E]; ring
        _ ≤ CE / γ := div_le_div_of_nonneg_right hEt hγ.le
    have hp1 : |2 * α * t ^ (2 * α - 1) * (f (x t) - fStar)| ≤ (2 * α / T₀) * (CE / γ) := by
      have hval_nn : 0 ≤ 2 * α * t ^ (2 * α - 1) * (f (x t) - fStar) :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht_pos.le _))
          (hpl.sub_nonneg (x t))
      rw [abs_of_nonneg hval_nn, Real.rpow_sub_one ht_pos.ne' (2 * α),
        show 2 * α * (t ^ (2 * α) / t) * (f (x t) - fStar) = (2 * α / t) * g t by
          dsimp only [g]; ring]
      exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hT₀_pos ht) hg_le_CE
        (hg_nonneg t ht) (by positivity)
    have hp2 : |t ^ (2 * α) * ⟪gradient f (x t), deriv x t⟫_ℝ| ≤
        (1 / β) * (CE + 3 * β ^ 2 * L * (CE / γ)) := by
      have hr_nn : 0 ≤ t ^ (2 * α) := Real.rpow_nonneg ht_pos.le _
      rw [abs_mul, abs_of_nonneg hr_nn]
      have hm1 := mul_le_mul_of_nonneg_left
        (abs_inner_le_div_mul_norm_add_sq hβ (gradient f (x t)) (deriv x t)) hr_nn
      have hkin : t ^ (2 * α) * ((1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2) ≤ CE := by
        have hle_ε : (1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2 ≤ ε t := by
          dsimp only [ε]; rw [avdhEnergy_def]
          linarith [mul_nonneg hγ.le (hpl.sub_nonneg (x t))]
        exact (mul_le_mul_of_nonneg_left hle_ε hr_nn).trans hEt
      have hgrad_le : t ^ (2 * α) * ((3 / 2 : ℝ) * β ^ 2 * ‖gradient f (x t)‖ ^ 2) ≤
          3 * β ^ 2 * L * (CE / γ) := by
        have hself := norm_grad_sq_le_two_mul_sub_of_hasLipschitzGrad hL hpl.le_apply (x t)
        have hm2 := mul_le_mul_of_nonneg_left hself
          (by positivity : (0 : ℝ) ≤ t ^ (2 * α) * ((3 / 2 : ℝ) * β ^ 2))
        have hL_nn := hL.nonneg
        calc
          t ^ (2 * α) * ((3 / 2 : ℝ) * β ^ 2 * ‖gradient f (x t)‖ ^ 2) =
              t ^ (2 * α) * ((3 / 2 : ℝ) * β ^ 2) * ‖gradient f (x t)‖ ^ 2 := by ring
          _ ≤ t ^ (2 * α) * ((3 / 2 : ℝ) * β ^ 2) * (2 * L * (f (x t) - fStar)) := hm2
          _ = 3 * β ^ 2 * L * g t := by dsimp only [g]; ring
          _ ≤ 3 * β ^ 2 * L * (CE / γ) := mul_le_mul_of_nonneg_left hg_le_CE (by positivity)
      calc
        t ^ (2 * α) * |⟪gradient f (x t), deriv x t⟫_ℝ| ≤
            (1 / β) * (t ^ (2 * α) * ((1 / 2 : ℝ) * ‖deriv x t + β • gradient f (x t)‖ ^ 2) +
              t ^ (2 * α) * ((3 / 2 : ℝ) * β ^ 2 * ‖gradient f (x t)‖ ^ 2)) := by
          refine hm1.trans_eq ?_; ring
        _ ≤ (1 / β) * (CE + 3 * β ^ 2 * L * (CE / γ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hkin hgrad_le) (one_div_nonneg.2 hβ.le)
    exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
  exact tendsto_zero_of_deriv_le_neg_mul (mul_pos hμβ hγ) hM_nn hE_nonneg hg_nonneg
    hE_deriv hE_le hg_deriv hg_bound

/-- **Asymptotic `o(1 / t ^ (2 * α))` convergence rate under Polyak–Łojasiewicz and
`L`-smoothness** (without requiring convexity of `f`). -/
theorem avdh_suboptimality_isLittleO_of_isPolyakLojasiewicz
    {α β γ r μ L fStar : ℝ} {f : H → ℝ} {x : ℝ → H}
    (hgrad : Differentiable ℝ (gradient f))
    (hL : TauCeti.HasLipschitzGrad L f (gradient f))
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f))
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hr : r = α * β)
    (hx : IsAVDHTrajectoryOnIoi α β γ r f x) :
    (fun t : ℝ ↦ f (x t) - fStar) =o[atTop] (fun t : ℝ ↦ 1 / t ^ (2 * α)) := by
  have hlim := avdh_tendsto_rpow_mul_sub_zero hgrad hL hpl hα hβ hγ hr hx
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨S, hS⟩ := hlim c hc
  filter_upwards [eventually_ge_atTop (max S 1)] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_right S 1).trans ht)
  have hr_pos : 0 < t ^ (2 * α) := Real.rpow_pos_of_pos ht_pos _
  have hlt := hS t ((le_max_left S 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hr_pos.le (hpl.sub_nonneg (x t)))] at hlt
  rw [Real.norm_of_nonneg (hpl.sub_nonneg (x t)),
    Real.norm_of_nonneg (one_div_nonneg.2 hr_pos.le), mul_one_div]
  exact (le_div_iff₀' hr_pos).2 hlt.le

/-- **Non-degenerate Hilbert-space witness for the Polyak–Łojasiewicz dynamics theorems.**
On any nontrivial real Hilbert space `H`, for `f(z) = (1 / 2) * ‖z‖ ^ 2` (`μ = L = 1`, `fStar = 0`)
and parameters `α = 1`, `β = 3`, `γ = 2`, `r = 3`, there exist `x₀ ≠ 0`, `v₀ = -3 • x₀`, and an
explicit `C^∞` curve `x(t) = ((1 - t) * exp(-2 * t)) • x₀` satisfying `x 0 ≠ 0`, `deriv x 0 ≠ 0`,
`IsAVDHIVPSolution 1 3 2 3 f x₀ v₀ x`, and all hypotheses of both regimes and the asymptotic
`o(1 / t ^ (2 * α))` rate. -/
theorem exists_nontrivial_avdh_pl_witness [Nontrivial H] :
    ∃ (f : H → ℝ) (x₀ v₀ : H) (x : ℝ → H),
      Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
        TauCeti.IsPolyakLojasiewicz 1 0 f (gradient f) ∧
        ContDiff ℝ ⊤ x ∧ x 0 ≠ 0 ∧ deriv x 0 ≠ 0 ∧
        v₀ = -(3 : ℝ) • gradient f x₀ ∧ IsAVDHIVPSolution 1 3 2 3 f x₀ v₀ x := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun z ↦ (1 / 2) * ‖z‖ ^ 2
  have hgrad_eq : gradient f = id := by
    ext z
    simpa [f] using TauCeti.gradient_mul_norm_sq_add (E := H) 1 0 z
  have hf_eq_div : f = fun z : H ↦ ‖z‖ ^ 2 / 2 := funext fun _ ↦ by dsimp only [f]; ring
  have hf_lip : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    rw [hgrad_eq, hf_eq_div]
    exact TauCeti.hasLipschitzGrad_half_norm_sq
  have hf_diff : Differentiable ℝ f := fun z ↦ (hf_lip.hasFDerivAt z).differentiableAt
  have hgrad_diff : Differentiable ℝ (gradient f) := hgrad_eq ▸ differentiable_id
  have hf_pl : TauCeti.IsPolyakLojasiewicz 1 0 f (gradient f) :=
    TauCeti.isPolyakLojasiewicz_iff.2 ⟨one_pos, fun z ↦ ⟨by dsimp only [f]; positivity, by
      rw [hgrad_eq, id_eq]; dsimp only [f]; ring_nf; exact le_rfl⟩⟩
  let v₀ : H := -(3 : ℝ) • x₀
  let φ : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (-2 * t)
  let φ' : ℝ → ℝ := fun t ↦ (2 * t - 3) * Real.exp (-2 * t)
  let φ'' : ℝ → ℝ := fun t ↦ (8 - 4 * t) * Real.exp (-2 * t)
  let x : ℝ → H := fun t ↦ φ t • x₀
  have hx_cd : ContDiff ℝ ⊤ x := by dsimp only [x, φ]; fun_prop
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_mul
      (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp)).congr_deriv (by dsimp only [φ']; ring)
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦
    ((((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const (3 : ℝ)).fun_mul
      (((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp)).congr_deriv (by dsimp only [φ'']; ring)
  have hderiv_eq : deriv x = fun t : ℝ ↦ φ' t • x₀ :=
    funext fun t ↦ ((hφ_deriv t).smul_const x₀).deriv
  have hx_deriv2 : ∀ t : ℝ, HasDerivAt (deriv x) (φ'' t • x₀) t := fun t ↦ by
    rw [hderiv_eq]; exact (hφ'_deriv t).smul_const x₀
  have hx0 : x 0 = x₀ := by simp [x, φ]
  have hdx0 : deriv x 0 = v₀ := by rw [hderiv_eq]; simp [φ', v₀]
  have hsol : IsAVDHIVPSolution 1 3 2 3 f x₀ v₀ x := by
    refine IsAVDHIVPSolution.of_contDiff (hx_cd.of_le le_top) hx0 hdx0 fun t ht ↦ ?_
    rw [(hx_deriv2 t).deriv, hderiv_eq, hgrad_eq, fderiv_id, ContinuousLinearMap.id_apply, id_eq]
    dsimp only [x]
    have hscalar : φ'' t + (1 / t) * φ' t + 3 * φ' t + (2 + 3 / t) * φ t = 0 := by
      dsimp only [φ, φ', φ'']; have ht_ne : t ≠ 0 := ht.ne'; field_simp; ring
    calc
      φ'' t • x₀ + (1 / t) • (φ' t • x₀) + (3 : ℝ) • (φ' t • x₀) + (2 + 3 / t) • (φ t • x₀) =
          (φ'' t + (1 / t) * φ' t + 3 * φ' t + (2 + 3 / t) * φ t) • x₀ := by
        simp only [smul_smul, ← add_smul]
      _ = 0 := by rw [hscalar, zero_smul]
  exact ⟨f, x₀, v₀, x, hf_diff, hgrad_diff, hf_lip, hf_pl, hx_cd, hx0.symm ▸ hx₀,
    hdx0 ▸ smul_ne_zero (by norm_num) hx₀, by dsimp only [v₀, f]; rw [hgrad_eq]; rfl, hsol⟩

end PolyakLojasiewicz

end Papers.arxiv_2506_21730

end
